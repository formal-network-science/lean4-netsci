module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card

/-! # Multigraphs

A multigraph on the vertices `V` has parallel edges and self-loops: it is the number of edges
`mult e` joining the two ends of each unordered pair `e : Sym2 V`, `mult s(i, i)` being the number
of self-loops on `i`. This is the graph of the configuration model and of the microcanonical
stochastic block model, which draw their edges by pairing half-edges.

* `Multigraph.adj`: the adjacency counts `A_ij`, a self-loop counted twice, so that `A` is
  symmetric with an even diagonal and the degree of a vertex is the sum of its row.
* `Multigraph.sum_degree`: the handshake lemma, `∑_i k_i = 2 E`.
* `Multigraph.ofAdj`: the multigraph with given adjacency counts, the inverse of `adj` on the
  symmetric matrices with an even diagonal (`adj_ofAdj`, `ofAdj_adj`).
* `Multigraph.equivMultiset`: a multigraph on finitely many vertices is the multiset of its edges.
* `Multigraph.ofSimpleGraph`: a simple graph as a multigraph, with the same degrees and edges. -/

@[expose] public section

open Finset

namespace NetworkScience

/-- A multigraph on the vertices `V`, with parallel edges and self-loops: the number of edges
joining the two ends of each unordered pair of vertices, `mult s(i, i)` being the number of
self-loops on `i`. -/
@[ext]
structure Multigraph (V : Type*) where
  /-- The number of edges joining the two ends of an unordered pair of vertices. -/
  mult : Sym2 V → ℕ

namespace Multigraph

variable {V : Type*} [DecidableEq V]

section Adj

variable (G : Multigraph V)

/-- The adjacency count `A_ij`: the number of edges joining `i` and `j`, a self-loop counted
twice, so that the degree of a vertex is the sum of its row. -/
def adj (i j : V) : ℕ := if i = j then 2 * G.mult s(i, j) else G.mult s(i, j)

theorem adj_of_ne {i j : V} (h : i ≠ j) : G.adj i j = G.mult s(i, j) := by simp [adj, h]

theorem adj_self (i : V) : G.adj i i = 2 * G.mult s(i, i) := by simp [adj]

theorem adj_comm (i j : V) : G.adj i j = G.adj j i := by
  by_cases h : i = j
  · rw [h]
  · rw [adj_of_ne G h, adj_of_ne G (Ne.symm h), Sym2.eq_swap]

theorem even_adj_self (i : V) : Even (G.adj i i) := by
  rw [adj_self]
  exact even_two_mul _

/-- The ordered pairs of vertices whose unordered pair is `e` carry twice the edges on `e`. -/
theorem sum_adj_fiber [Fintype V] (e : Sym2 V) :
    ∑ p : V × V with s(p.1, p.2) = e, G.adj p.1 p.2 = 2 * G.mult e := by
  induction e using Sym2.ind with
  | h a b =>
    by_cases hab : a = b
    · subst hab
      have hfib : ({p : V × V | s(p.1, p.2) = s(a, a)} : Finset (V × V)) = {(a, a)} := by
        ext ⟨x, y⟩
        simp
      rw [hfib, sum_singleton, adj_self]
    · have hfib : ({p : V × V | s(p.1, p.2) = s(a, b)} : Finset (V × V)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp
      rw [hfib, sum_pair (by simp [hab]), adj_of_ne G hab, adj_of_ne G (Ne.symm hab),
        Sym2.eq_swap, two_mul]

/-- Summing the adjacency counts over the ordered pairs of vertices whose unordered pair has the
property `P` counts each edge with that property twice. -/
theorem sum_adj_filter [Fintype V] (P : Sym2 V → Prop) [DecidablePred P] :
    ∑ p : V × V with P s(p.1, p.2), G.adj p.1 p.2 = 2 * ∑ e : Sym2 V with P e, G.mult e := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
    (t := ({e | P e} : Finset (Sym2 V))) (fun p hp => by simpa using hp), mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← sum_adj_fiber, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  simpa using he

end Adj

section Degree

variable [Fintype V] (G : Multigraph V)

/-- The degree of a vertex: the number of edge ends at it, a self-loop counting twice. -/
def degree (i : V) : ℕ := ∑ j, G.adj i j

/-- The number of edges, self-loops included. -/
def numEdges : ℕ := ∑ e : Sym2 V, G.mult e

theorem sum_adj_prod : ∑ p : V × V, G.adj p.1 p.2 = 2 * G.numEdges := by
  simpa [numEdges] using G.sum_adj_filter (fun _ => True)

/-- The handshake lemma: the degrees add up to twice the number of edges. -/
theorem sum_degree : ∑ i, G.degree i = 2 * G.numEdges := by
  rw [← sum_adj_prod, Fintype.sum_prod_type]
  rfl

end Degree

section OfAdj

/-- The multigraph with adjacency counts `A`, when `A` is symmetric with an even diagonal
(`adj_ofAdj`): `A_ij` edges join `i ≠ j`, and `i` has `A_ii / 2` self-loops. On any other matrix
it takes the mean of `A_ij` and `A_ji`, and half of `A_ii`, rounded down. -/
def ofAdj (A : V → V → ℕ) : Multigraph V where
  mult := Sym2.lift ⟨fun i j => if i = j then A i j / 2 else (A i j + A j i) / 2, fun i j => by
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, add_comm]⟩

variable {A : V → V → ℕ}

@[simp]
theorem ofAdj_mult_self (A : V → V → ℕ) (i : V) : (ofAdj A).mult s(i, i) = A i i / 2 := by
  simp [ofAdj]

theorem ofAdj_mult_of_ne {i j : V} (hA : A i j = A j i) (h : i ≠ j) : (ofAdj A).mult s(i, j) = A i j := by
  simp only [ofAdj, Sym2.lift_mk, h, ite_false]
  omega

theorem adj_ofAdj (hsymm : ∀ i j, A i j = A j i) (heven : ∀ i, Even (A i i)) :
    (ofAdj A).adj = A := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [adj_self, ofAdj_mult_self]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (heven i))
  · rw [adj_of_ne _ h, ofAdj_mult_of_ne (hsymm i j) h]

@[simp]
theorem ofAdj_adj (G : Multigraph V) : ofAdj G.adj = G := by
  ext e
  induction e using Sym2.ind with
  | h i j =>
    by_cases h : i = j
    · subst h
      simp [adj_self]
    · rw [ofAdj_mult_of_ne (G.adj_comm i j) h, adj_of_ne _ h]

/-- A multigraph is determined by its adjacency counts. -/
theorem adj_injective : Function.Injective (adj : Multigraph V → V → V → ℕ) :=
  Function.LeftInverse.injective ofAdj_adj

theorem adj_inj {G H : Multigraph V} : G.adj = H.adj ↔ G = H :=
  adj_injective.eq_iff

end OfAdj

section Multiset

variable [Fintype V]

/-- A multigraph on finitely many vertices is the multiset of its edges. -/
noncomputable def equivMultiset : Multigraph V ≃ Multiset (Sym2 V) where
  toFun G := Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm G.mult)
  invFun m := ⟨fun e => m.count e⟩
  left_inv G := by
    ext e
    simp
  right_inv m := by
    ext e
    simp

@[simp]
theorem count_equivMultiset (G : Multigraph V) (e : Sym2 V) :
    (equivMultiset G).count e = G.mult e := by
  simp [equivMultiset]

@[simp]
theorem equivMultiset_symm_mult (m : Multiset (Sym2 V)) (e : Sym2 V) :
    (equivMultiset.symm m).mult e = m.count e :=
  rfl

theorem card_equivMultiset (G : Multigraph V) : Multiset.card (equivMultiset G) = G.numEdges := by
  simp [equivMultiset, numEdges, Finsupp.card_toMultiset, Finsupp.sum_fintype]

end Multiset

section SimpleGraph

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A simple graph as a multigraph: one edge on each of its edges, and no self-loop. -/
def ofSimpleGraph : Multigraph V where
  mult e := if e ∈ H.edgeSet then 1 else 0

theorem adj_ofSimpleGraph (i j : V) : (ofSimpleGraph H).adj i j = if H.Adj i j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [adj_self, ofSimpleGraph]
  · simp [adj_of_ne _ h, ofSimpleGraph]

theorem degree_ofSimpleGraph [Fintype V] (i : V) : (ofSimpleGraph H).degree i = H.degree i := by
  simp only [degree, adj_ofSimpleGraph, sum_boole, Nat.cast_id]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

omit [DecidableEq V] in
theorem numEdges_ofSimpleGraph [Fintype V] : (ofSimpleGraph H).numEdges = #H.edgeFinset := by
  simp only [numEdges, ofSimpleGraph, sum_boole, Nat.cast_id]
  congr 1
  ext e
  simp

end SimpleGraph

end Multigraph

end NetworkScience
