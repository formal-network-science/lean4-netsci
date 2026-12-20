module

public import NetworkScience.Multigraph.Basic
public import NetworkScience.Partition.Basic

/-! # The block counts of a multigraph, and its quotient by a partition

For a multigraph `G` and a partition `b : V → β` of its vertices:

* `blockEdges G b r s`, the block count `e_rs`: the number of edge ends in block `r` whose other end
  is in block `s`. It is the number of edges between `r` and `s` when `r ≠ s`, and twice the number
  of edges inside `r` when `r = s`, a self-loop counting twice, as in Karrer and Newman (2011) and
  Peixoto (2017), and in graph-tool's `BlockState`. The matrix `e` is symmetric with an even
  diagonal.
* `blockDegree G b r = ∑_s e_rs = ∑_{i ∈ r} k_i`, and `∑_r e_r = 2 E`.
* `quotient G b`, the multigraph of the blocks: each edge of `G` becomes an edge between the blocks
  of its ends. Its adjacency counts are the block counts (`adj_quotient`), it has the same edges
  (`numEdges_quotient`), and taking quotients composes (`quotient_quotient`), which is how the
  levels of a nested stochastic block model are built: the graph of each level is the quotient of
  the one below. -/

@[expose] public section

open Finset

namespace NetworkScience

namespace Multigraph

variable {V β γ : Type*} [DecidableEq V] [Fintype V] [DecidableEq β] (G : Multigraph V)
  (b : V → β)

/-- The block count `e_rs`: the number of edge ends in block `r` whose other end is in block `s`;
the edges between `r` and `s` when `r ≠ s`, twice the edges inside `r` when `r = s`. -/
def blockEdges (r s : β) : ℕ := ∑ i with b i = r, ∑ j with b j = s, G.adj i j

/-- The degree `e_r` of block `r`: the number of edge ends in it. -/
def blockDegree [Fintype β] (r : β) : ℕ := ∑ s, G.blockEdges b r s

theorem blockEdges_eq_sum_ite (r s : β) :
    G.blockEdges b r s = ∑ i, ∑ j, if b i = r ∧ b j = s then G.adj i j else 0 := by
  simp only [blockEdges, sum_filter, ite_and]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem blockEdges_eq_sum_prod (r s : β) :
    G.blockEdges b r s = ∑ p : V × V with b p.1 = r ∧ b p.2 = s, G.adj p.1 p.2 := by
  rw [blockEdges_eq_sum_ite, sum_filter, Fintype.sum_prod_type]

theorem blockEdges_comm (r s : β) : G.blockEdges b r s = G.blockEdges b s r := by
  rw [blockEdges_eq_sum_ite, blockEdges_eq_sum_ite, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [adj_comm]
  exact if_congr and_comm rfl rfl

/-- Twice the edges whose ends are in the blocks `r` and `s`: `2 e_rs` when `r ≠ s`, and `e_rr`
when `r = s`. -/
private theorem sum_adj_map_eq (r s : β) :
    ∑ p : V × V with s(b p.1, b p.2) = s(r, s), G.adj p.1 p.2 =
      2 * ∑ e : Sym2 V with e.map b = s(r, s), G.mult e :=
  G.sum_adj_filter (fun e => e.map b = s(r, s))

theorem blockEdges_self (r : β) :
    G.blockEdges b r r = 2 * ∑ e : Sym2 V with e.map b = s(r, r), G.mult e := by
  rw [← sum_adj_map_eq, blockEdges_eq_sum_prod]
  congr 1
  ext p
  simp

theorem blockEdges_of_ne {r s : β} (h : r ≠ s) :
    G.blockEdges b r s = ∑ e : Sym2 V with e.map b = s(r, s), G.mult e := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [← sum_adj_map_eq, two_mul]
  nth_rewrite 2 [blockEdges_comm]
  rw [blockEdges_eq_sum_prod, blockEdges_eq_sum_prod, ← sum_union]
  · congr 1
    ext p
    simp
  · exact disjoint_filter.2 fun p _ h1 h2 => h (h1.1.symm.trans h2.1)

theorem even_blockEdges_self (r : β) : Even (G.blockEdges b r r) := by
  rw [blockEdges_self]
  exact even_two_mul _

/-- The degree of a block is the sum of the degrees of its vertices. -/
theorem blockDegree_eq_sum_degree [Fintype β] (r : β) :
    G.blockDegree b r = ∑ i with b i = r, G.degree i := by
  simp only [blockDegree, blockEdges, degree]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_fiberwise univ b (G.adj i)

/-- The degrees of the blocks add up to twice the number of edges. -/
theorem sum_blockDegree [Fintype β] : ∑ r, G.blockDegree b r = 2 * G.numEdges := by
  simp only [blockDegree_eq_sum_degree]
  rw [sum_fiberwise univ b G.degree, sum_degree]

/-- The quotient of `G` by the partition `b`, the multigraph of the blocks: each edge of `G`
becomes an edge between the blocks of its ends, a self-loop when they are in one block. -/
def quotient : Multigraph β where
  mult e' := ∑ e with e.map b = e', G.mult e

/-- The adjacency counts of the quotient are the block counts. -/
theorem adj_quotient (r s : β) : (G.quotient b).adj r s = G.blockEdges b r s := by
  by_cases h : r = s
  · subst h
    rw [adj_self, blockEdges_self]
    rfl
  · rw [adj_of_ne _ h, blockEdges_of_ne _ _ h]
    rfl

theorem degree_quotient [Fintype β] (r : β) : (G.quotient b).degree r = G.blockDegree b r := by
  simp only [degree, adj_quotient, blockDegree]

omit [DecidableEq V] in
theorem numEdges_quotient [Fintype β] : (G.quotient b).numEdges = G.numEdges :=
  sum_fiberwise univ (Sym2.map b) G.mult

omit [DecidableEq V] in
/-- Taking quotients composes: the quotient by `b`, then by `c`, is the quotient by `c ∘ b`. -/
theorem quotient_quotient [Fintype β] [DecidableEq γ] (c : β → γ) :
    (G.quotient b).quotient c = G.quotient (c ∘ b) := by
  ext e''
  simp only [quotient]
  rw [← sum_fiberwise_of_maps_to (g := Sym2.map b) (s := {e | e.map (c ∘ b) = e''})
    (t := {e' | e'.map c = e''}) (fun e he => by simpa [Sym2.map_map] using he)]
  refine sum_congr rfl fun e' he' => ?_
  rw [filter_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and, iff_and_self]
  rintro rfl
  simpa [Sym2.map_map] using he'

/-- Merging the blocks by `c` adds up their block counts. -/
theorem blockEdges_comp [Fintype β] [DecidableEq γ] (c : β → γ) (t u : γ) :
    G.blockEdges (c ∘ b) t u = ∑ r with c r = t, ∑ s with c s = u, G.blockEdges b r s := by
  rw [← adj_quotient, ← quotient_quotient, adj_quotient]
  simp only [blockEdges, adj_quotient]

end Multigraph

end NetworkScience
