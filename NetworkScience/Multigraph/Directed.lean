module

public import Mathlib.Combinatorics.Digraph.Basic
public import NetworkScience.Multigraph.Basic
public import NetworkScience.Partition.Basic

/-! # Directed multigraphs

A directed multigraph on the vertices `V` has parallel edges and self-loops: it is the number of
edges `adj i j` from each vertex `i` to each vertex `j`, a self-loop counted once.

* `outDegree`, `inDegree`, `numEdges`, and `sum_outDegree`, `sum_inDegree`: both kinds of degree
  add up to the number of edges.
* `blockEdges G b r s`, the block count `e_rs`: the number of edges from block `r` to block `s`,
  the edges inside `r` counted once when `r = s`, as in Peixoto (2012) and graph-tool's directed
  `BlockState`; `blockOutDegree` and `blockInDegree` are its row and column sums.
* `quotient G b`, the directed multigraph of the blocks, whose adjacency counts are the block
  counts; taking quotients composes.
* `ofDigraph`: a digraph of Mathlib as a directed multigraph, and `IsLoopless`.
* `equivMultiset`: a directed multigraph on finitely many vertices is the multiset of its edges,
  each an ordered pair of vertices. -/

@[expose] public section

open Finset

namespace NetworkScience

namespace Multigraph

/-- A directed multigraph on the vertices `V`, with parallel edges and self-loops: the number of
edges from each vertex to each vertex, a self-loop counted once. -/
@[ext]
structure Directed (V : Type*) where
  /-- The number of edges from the first vertex to the second. -/
  adj : V → V → ℕ

namespace Directed

variable {V β γ : Type*}

section Degree

variable [Fintype V] (G : Directed V)

/-- The out-degree of a vertex: the number of edges leaving it. -/
def outDegree (i : V) : ℕ := ∑ j, G.adj i j

/-- The in-degree of a vertex: the number of edges entering it. -/
def inDegree (j : V) : ℕ := ∑ i, G.adj i j

/-- The number of edges, self-loops included. -/
def numEdges : ℕ := ∑ i, ∑ j, G.adj i j

theorem sum_outDegree : ∑ i, G.outDegree i = G.numEdges := rfl

theorem sum_inDegree : ∑ j, G.inDegree j = G.numEdges := sum_comm

end Degree

section Blocks

variable [Fintype V] [DecidableEq β] (G : Directed V) (b : V → β)

/-- The block count `e_rs`: the number of edges from block `r` to block `s`, the edges inside `r`
counted once when `r = s`. -/
def blockEdges (r s : β) : ℕ := ∑ i with b i = r, ∑ j with b j = s, G.adj i j

/-- The out-degree `e_r⁺` of block `r`: the number of edges leaving its vertices. -/
def blockOutDegree [Fintype β] (r : β) : ℕ := ∑ s, G.blockEdges b r s

/-- The in-degree `e_s⁻` of block `s`: the number of edges entering its vertices. -/
def blockInDegree [Fintype β] (s : β) : ℕ := ∑ r, G.blockEdges b r s

theorem blockEdges_eq_sum_ite (r s : β) :
    G.blockEdges b r s = ∑ i, ∑ j, if b i = r ∧ b j = s then G.adj i j else 0 := by
  simp only [blockEdges, sum_filter, ite_and]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem blockOutDegree_eq_sum [Fintype β] (r : β) :
    G.blockOutDegree b r = ∑ i with b i = r, G.outDegree i := by
  simp only [blockOutDegree, blockEdges, outDegree]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_fiberwise univ b (G.adj i)

theorem blockInDegree_eq_sum [Fintype β] (s : β) :
    G.blockInDegree b s = ∑ j with b j = s, G.inDegree j := by
  simp only [blockInDegree, blockEdges, inDegree]
  rw [sum_fiberwise univ b, sum_comm]

theorem sum_blockOutDegree [Fintype β] : ∑ r, G.blockOutDegree b r = G.numEdges := by
  simp only [blockOutDegree_eq_sum]
  exact sum_fiberwise univ b G.outDegree

theorem sum_blockInDegree [Fintype β] : ∑ s, G.blockInDegree b s = G.numEdges := by
  simp only [blockInDegree_eq_sum]
  rw [sum_fiberwise univ b G.inDegree, sum_inDegree]

/-- The quotient of `G` by the partition `b`, the directed multigraph of the blocks: each edge of
`G` becomes an edge from the block of its tail to the block of its head. -/
def quotient : Directed β where
  adj := G.blockEdges b

@[simp]
theorem adj_quotient (r s : β) : (G.quotient b).adj r s = G.blockEdges b r s := rfl

theorem numEdges_quotient [Fintype β] : (G.quotient b).numEdges = G.numEdges := by
  rw [← sum_blockOutDegree G b]
  rfl

/-- Merging the blocks by `c` adds up their block counts. -/
theorem blockEdges_comp [Fintype β] [DecidableEq γ] (c : β → γ) (t u : γ) :
    G.blockEdges (c ∘ b) t u = ∑ r with c r = t, ∑ s with c s = u, G.blockEdges b r s := by
  simp only [blockEdges, Function.comp_apply]
  rw [← sum_fiberwise_of_maps_to (g := b) (t := {r | c r = t}) (fun i hi => by simpa using hi)]
  refine sum_congr rfl fun r hr => ?_
  rw [filter_filter, sum_comm]
  rw [← sum_fiberwise_of_maps_to (g := b) (t := {s | c s = u}) (fun j hj => by simpa using hj)]
  refine sum_congr rfl fun s hs => ?_
  rw [filter_filter, sum_comm]
  have hr' : c r = t := by simpa using hr
  have hs' : c s = u := by simpa using hs
  congr 1
  · ext i
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hr'
  · ext i
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hs'

/-- Taking quotients composes: the quotient by `b`, then by `c`, is the quotient by `c ∘ b`. -/
theorem quotient_quotient [Fintype β] [DecidableEq γ] (c : β → γ) :
    (G.quotient b).quotient c = G.quotient (c ∘ b) := by
  ext t u
  rw [adj_quotient, adj_quotient, blockEdges_comp]
  rfl

end Blocks

section Digraph

variable (H : Digraph V) [DecidableRel H.Adj]

/-- A digraph of Mathlib as a directed multigraph: one edge on each of its arcs, its self-loops
included. -/
def ofDigraph : Directed V where
  adj i j := if H.Adj i j then 1 else 0

/-- A directed multigraph without self-loops. -/
def IsLoopless (G : Directed V) : Prop := ∀ i, G.adj i i = 0

theorem isLoopless_ofDigraph_iff : (ofDigraph H).IsLoopless ↔ ∀ i, ¬H.Adj i i := by
  simp [IsLoopless, ofDigraph]

theorem outDegree_ofDigraph [Fintype V] (i : V) :
    (ofDigraph H).outDegree i = #{j | H.Adj i j} := by
  simp [outDegree, ofDigraph, sum_boole]

theorem inDegree_ofDigraph [Fintype V] (j : V) :
    (ofDigraph H).inDegree j = #{i | H.Adj i j} := by
  simp [inDegree, ofDigraph, sum_boole]

end Digraph

section Multiset

variable [Fintype V] [DecidableEq V]

/-- A directed multigraph on finitely many vertices is the multiset of its edges, each the ordered
pair of its tail and its head. -/
noncomputable def equivMultiset : Directed V ≃ Multiset (V × V) where
  toFun G := Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm fun p => G.adj p.1 p.2)
  invFun m := ⟨fun i j => m.count (i, j)⟩
  left_inv G := by
    ext i j
    simp
  right_inv m := by
    ext p
    simp

@[simp]
theorem count_equivMultiset (G : Directed V) (i j : V) :
    (equivMultiset G).count (i, j) = G.adj i j := by
  simp [equivMultiset]

end Multiset

end Directed

end Multigraph

end NetworkScience
