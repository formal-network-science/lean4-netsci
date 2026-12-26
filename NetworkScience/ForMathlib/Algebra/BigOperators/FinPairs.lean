module

public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

/-! # Sums and products over pairs of indices in `Fin n`

Splitting a sum or a product over all pairs `(i, j)` into the pairs `i < j`, `j < i` and the
diagonal, or over the pairs `i ≤ j`; for a symmetric function, the full product as a square times
the diagonal; and grouping a sum or a product over all pairs by the values of a map at the two
indices. The splittings are those of `NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum`, for
any finite linear order. -/

@[expose] public section

open Finset

namespace Fin

variable {n K : ℕ}

/-- A product over all pairs, split into the pairs `i < j`, the pairs `j < i` and the diagonal. -/
@[to_additive /-- A sum over all pairs, split into the pairs `i < j`, the pairs `j < i` and the
diagonal. -/]
theorem prod_pairs_split {M : Type*} [CommMonoid M] (H : Fin n → Fin n → M) :
    ∏ i, ∏ j, H i j = (∏ i, ∏ j with i < j, H i j) * (∏ i, ∏ j with i < j, H j i) * ∏ i, H i i := by
  simp only [Fintype.prod_prod_eq_prod_lt_mul, Finset.prod_mul_distrib]

/-- For a symmetric `H`, a product over all pairs is the square of the product over the pairs
`i < j`, times the diagonal. -/
theorem prod_pairs_symm {M : Type*} [CommMonoid M] {H : Fin n → Fin n → M}
    (hH : ∀ i j, H i j = H j i) :
    ∏ i, ∏ j, H i j = (∏ i, ∏ j with i < j, H i j) ^ 2 * ∏ i, H i i := by
  rw [prod_pairs_split, sq]
  congr 2
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => (hH i j).symm


/-- For a symmetric `F`, a sum over the pairs `i < j` and half the diagonal is half the sum over
all pairs. -/
theorem sum_lt_add_half_diag {F : Fin n → Fin n → ℝ} (hF : ∀ i j, F i j = F j i) :
    (∑ i, ∑ j with i < j, F i j) + ∑ i, F i i / 2 = (1 / 2) * ∑ i, ∑ j, F i j := by
  rw [Fintype.sum_lt_add_sum_diag_div_two hF]
  ring

/-- Grouping a product over all pairs of indices by the values of `g` at the two indices. -/
@[to_additive /-- Grouping a sum over all pairs of indices by the values of `g` at the two indices.
-/]
theorem prod_pairs_by_groups {M : Type*} [CommMonoid M] (g : Fin n → Fin K)
    (F : Fin K → Fin K → Fin n → Fin n → M) :
    ∏ i, ∏ j, F (g i) (g j) i j =
      ∏ r, ∏ s, ∏ i, ∏ j, if g i = r ∧ g j = s then F r s i j else 1 := by
  have : ∀ i j, F (g i) (g j) i j =
      ∏ r, ∏ s, if g i = r ∧ g j = s then F r s i j else 1 := by
    intro i j
    rw [Finset.prod_eq_single (g i), Finset.prod_eq_single (g j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
    · intro r _ hr; apply Finset.prod_eq_one; intro s _; simp [Ne.symm hr]
    · simp
  simp_rw [this]
  set X : Fin K → Fin K → Fin n → Fin n → M := fun r s i j =>
    if g i = r ∧ g j = s then F r s i j else 1
  calc ∏ i, ∏ j, ∏ r, ∏ s, X r s i j
      = ∏ i, ∏ r, ∏ j, ∏ s, X r s i j := Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ r, ∏ i, ∏ j, ∏ s, X r s i j := Finset.prod_comm
    _ = ∏ r, ∏ i, ∏ s, ∏ j, X r s i j :=
        Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ r, ∏ s, ∏ i, ∏ j, X r s i j := Finset.prod_congr rfl fun r _ => Finset.prod_comm


/-- A product over the pairs `i ≤ j`, split into the pairs `i < j` and the diagonal. -/
theorem prod_pairs_le {M : Type*} [CommMonoid M] (F : Fin n → Fin n → M) :
    ∏ p : {p : Fin n × Fin n // p.1 ≤ p.2}, F p.1.1 p.1.2 =
      (∏ i, ∏ j with i < j, F i j) * ∏ i, F i i := by
  classical
  rw [← Finset.prod_subtype (univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) (by simp)
    (fun p => F p.1 p.2)]
  have hsplit : (univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2) =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2) ∪
        (univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    ext p; simp [le_iff_lt_or_eq]
  rw [hsplit, Finset.prod_union]
  · congr 1
    · rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => (Finset.prod_filter _ _).symm
    · rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => by simp [Finset.prod_ite_eq]
  · rw [Finset.disjoint_filter]
    intro p _ h h'
    exact h.ne h'


end Fin
