module

public import NetworkScience.ForMathlib.Combinatorics.Pairing
public import NetworkScience.Multigraph.Blocks

/-! # The configuration model: the multigraph of a pairing of half-edges

The half-edges form a finite type `S`, the half-edge `s` belongs to the vertex `v s`, and a
pairing `σ`, an involution of `S` with no fixed point, joins each half-edge to its partner. Each
pair `{s, σ s}` is an edge between `v s` and `v (σ s)`, a self-loop when they are one vertex. The
configuration model draws the pairing uniformly; the microcanonical degree-corrected stochastic
block model draws it uniformly among the pairings with given block counts.

* `ofPairing v σ`: the multigraph of the pairing. Its adjacency counts are the class-pair counts
  with the vertices as classes (`adj_ofPairing`), and the degree of a vertex is its number of
  half-edges (`degree_ofPairing`).
* `blockEdges_ofPairing`: its block counts are the class-pair counts with the blocks as classes,
  so that the pairings with given block counts are counted by
  `Equiv.Perm.card_isPairing_classPairCount`.
* `card_isPairing_ofPairing_eq`: a multigraph whose degrees are the numbers of half-edges comes
  from `∏_i k_i! / (∏_{i < j} A_ij! ∏_i A_ii!!)` pairings, `A` its adjacency counts, so that
  `A_ii!! = 2^{w_i} w_i!` for `w_i` self-loops on `i` (King 2004; Peixoto 2012, Section V).

O. D. King, *Comment on "Subgraphs in random networks"*, Physical Review E 70, 058101 (2004).
T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset Equiv.Perm

namespace NetworkScience

namespace Multigraph

variable {S V β : Type*} [Fintype S] [DecidableEq S] [DecidableEq V]

/-- The multigraph of a pairing `σ` of the half-edges, `v s` the vertex of the half-edge `s`:
each pair `{s, σ s}` is an edge between `v s` and `v (σ s)`. -/
def ofPairing (v : S → V) (σ : Equiv.Perm S) : Multigraph V := ofAdj (classPairCount v σ)

variable (v : S → V) {σ : Equiv.Perm S}

/-- The adjacency counts of the multigraph of a pairing are its class-pair counts, with the
vertices as classes. -/
theorem adj_ofPairing (hσ : IsPairing σ) : (ofPairing v σ).adj = classPairCount v σ :=
  adj_ofAdj (classPairCount_symm v hσ) (even_classPairCount_self v hσ)

theorem ofPairing_eq_iff (hσ : IsPairing σ) (G : Multigraph V) :
    ofPairing v σ = G ↔ classPairCount v σ = G.adj := by
  rw [← adj_inj, adj_ofPairing v hσ]

/-- The degree of a vertex in the multigraph of a pairing is its number of half-edges. -/
theorem degree_ofPairing [Fintype V] (hσ : IsPairing σ) (i : V) :
    (ofPairing v σ).degree i = #{s | v s = i} := by
  rw [degree, adj_ofPairing v hσ]
  exact sum_classPairCount v σ i

/-- The multigraph of a pairing has half as many edges as there are half-edges. -/
theorem two_mul_numEdges_ofPairing [Fintype V] (hσ : IsPairing σ) :
    2 * (ofPairing v σ).numEdges = Fintype.card S := by
  rw [← sum_degree]
  simp only [degree_ofPairing v hσ]
  rw [← card_univ, card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => mem_univ _)]

/-- The block counts of the multigraph of a pairing are its class-pair counts, with the block of
the vertex of each half-edge as its class. -/
theorem blockEdges_ofPairing [Fintype V] [DecidableEq β] (b : V → β) (hσ : IsPairing σ)
    (r s : β) : (ofPairing v σ).blockEdges b r s = classPairCount (b ∘ v) σ r s := by
  rw [classPairCount_comp v b σ r s, blockEdges, adj_ofPairing v hσ]

/-- King (2004): the pairings of the half-edges that make a multigraph `G` whose degrees are the
numbers of half-edges of its vertices number `∏_i k_i! / (∏_{i < j} A_ij! ∏_i A_ii!!)`, `A` the
adjacency counts of `G`. -/
theorem card_isPairing_ofPairing_eq [Fintype V] [LinearOrder V] (G : Multigraph V)
    (hdeg : ∀ i, G.degree i = #{s | v s = i}) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ofPairing v σ = G} *
        (∏ i, ∏ j with i < j, (G.adj i j).factorial) * ∏ i, (G.adj i i).doubleFactorial =
      ∏ i, (#{s | v s = i}).factorial := by
  obtain rfl : ‹DecidableEq V› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun σ =>
    and_congr_right fun hσ => ofPairing_eq_iff v hσ G)]
  exact card_isPairing_classPairCount_mul v G.adj_comm G.even_adj_self hdeg

end Multigraph

end NetworkScience
