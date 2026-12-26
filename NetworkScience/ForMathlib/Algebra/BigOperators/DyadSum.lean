module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Tactic.Ring

/-! # Sums and products over the pairs `i < j`, and over arrays given by their dyads

On a finite linear order `V`, a product over the ordered pairs of distinct elements is a product
over the pairs `i < j` of the two factors of the pair (`Fintype.prod_ne_eq_prod_lt`), a product over
all the ordered pairs has the diagonal as a further factor (`Fintype.prod_prod_eq_prod_lt_mul`), and
a product over the pairs `i < j` is one over the subtype of these pairs
(`Fintype.prod_lt_eq_prod_subtype`).

An array `x : V → V → α` with a constant diagonal is given by its dyads `(x i j, x j i)`, `i < j`
(`Equiv.dyads`). So the sum over all the arrays of a product over the dyads is the product over the
dyads of the sums over the values of one dyad (`Fintype.sum_prod_dyads`). In terms of probabilities:
if the dyads are independent, a statistic of one dyad has the expected value that it has under the
law of that dyad (`Fintype.sum_prod_dyads_mul`). These are the sums of the models with independent
dyads of Holland and Leinhardt (1981) and of Holland, Laskey and Leinhardt (1983). -/

@[expose] public section

open Finset

namespace Fintype

variable {V α M R : Type*} [Fintype V] [LinearOrder V]

section Pairs

variable [CommMonoid M]

/-- The product over the ordered pairs of distinct elements is the product over the pairs `i < j` of
the two factors of the pair. -/
@[to_additive /-- The sum over the ordered pairs of distinct elements is the sum over the pairs
`i < j` of the two terms of the pair. -/]
theorem prod_ne_eq_prod_lt (f : V → V → M) :
    ∏ i, ∏ j with j ≠ i, f i j = ∏ i, ∏ j with i < j, f i j * f j i := by
  have h1 : ∀ i, ∏ j with j ≠ i, f i j = (∏ j with i < j, f i j) * ∏ j with j < i, f i j := by
    intro i
    rw [← prod_union (disjoint_filter.2 fun j _ h h' ↦ lt_asymm h h')]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [mem_filter_univ, mem_union]
    exact ne_comm.trans lt_or_lt_iff_ne.symm
  simp only [h1, prod_mul_distrib]
  congr 1
  exact prod_comm' (by simp)

/-- A product over the ordered pairs, as a product over the pairs `i < j`, in both orders, and the
diagonal. -/
@[to_additive /-- A sum over the ordered pairs, as a sum over the pairs `i < j`, in both orders, and
the diagonal. -/]
theorem prod_prod_eq_prod_lt_mul (f : V → V → M) :
    ∏ i, ∏ j, f i j = (∏ i, ∏ j with i < j, f i j * f j i) * ∏ i, f i i := by
  rw [← prod_ne_eq_prod_lt, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [filter_ne', prod_erase_mul _ _ (mem_univ i)]

/-- The product over the pairs `i < j`, as a product over the subtype of these pairs. -/
@[to_additive /-- The sum over the pairs `i < j`, as a sum over the subtype of these pairs. -/]
theorem prod_lt_eq_prod_subtype (f : V → V → M) :
    ∏ i, ∏ j with i < j, f i j = ∏ e : {e : V × V // e.1 < e.2}, f e.1.1 e.1.2 := by
  rw [← Finset.prod_subtype (univ.filter fun e : V × V ↦ e.1 < e.2) (by simp)
    fun e : V × V ↦ f e.1 e.2, prod_filter, Fintype.prod_prod_type]
  simp only [prod_filter]

/-- Two products over the pairs `i < j` agree when their factors do. -/
@[to_additive /-- Two sums over the pairs `i < j` agree when their terms do. -/]
theorem prod_lt_congr {f f' : V → V → M} (h : ∀ i j, i < j → f i j = f' i j) :
    ∏ i, ∏ j with i < j, f i j = ∏ i, ∏ j with i < j, f' i j :=
  Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ h i j (by simpa using hj)

omit [LinearOrder V] in
/-- Two products over the ordered pairs of distinct elements agree when their factors do. -/
@[to_additive /-- Two sums over the ordered pairs of distinct elements agree when their terms
do. -/]
theorem prod_ne_congr [DecidableEq V] {f f' : V → V → M} (h : ∀ i j, i ≠ j → f i j = f' i j) :
    ∏ i, ∏ j with j ≠ i, f i j = ∏ i, ∏ j with j ≠ i, f' i j :=
  Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦
    h i j (Ne.symm (by simpa using hj))

end Pairs

/-- For a symmetric `f`, the sum over the pairs `i < j` and half the diagonal is half the sum over
the ordered pairs. -/
theorem sum_lt_add_sum_diag_div_two {f : V → V → ℝ} (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j with i < j, f i j + ∑ i, f i i / 2 = (∑ i, ∑ j, f i j) / 2 := by
  rw [sum_sum_eq_sum_lt_add, sum_lt_congr fun i j _ ↦ show f i j + f j i = 2 * f i j by
    rw [hf j i, two_mul]]
  simp only [← mul_sum, ← sum_div]
  ring

variable (V) in
/-- The numbers of the elements above each element add up to the number of the pairs. -/
theorem sum_card_filter_lt : ∑ i : V, #{j | i < j} = (card V).choose 2 := by
  have h := sum_ne_eq_sum_lt fun _ _ : V ↦ 1
  have h1 : ∀ i : V, #{j | j ≠ i} = card V - 1 := fun i ↦ by
    rw [filter_ne', card_erase_of_mem (mem_univ i), card_univ]
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h1, card_univ] at h
  rw [Nat.choose_two_right]
  omega

variable (V) in
/-- The number of the pairs `i < j`. -/
theorem card_subtype_fst_lt_snd : card {e : V × V // e.1 < e.2} = (card V).choose 2 := by
  rw [← sum_card_filter_lt, card_eq_sum_ones, ← sum_lt_eq_sum_subtype fun _ _ : V ↦ 1]
  simp

end Fintype

/-- The arrays with the diagonal `c` correspond to the families of dyads `(x i j, x j i)`,
`i < j`. -/
def Equiv.dyads {α : Type*} (V : Type*) [LinearOrder V] (c : α) :
    {x : V → V → α // ∀ i, x i i = c} ≃ ({e : V × V // e.1 < e.2} → α × α) where
  toFun x e := (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)
  invFun d := ⟨fun i j ↦ if h : i < j then (d ⟨(i, j), h⟩).1
    else if h : j < i then (d ⟨(j, i), h⟩).2 else c, fun i ↦ by simp⟩
  left_inv x := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [x.2 i]
    · simp [h, h.not_gt]
  right_inv d := by
    funext e
    simp [e.2, e.2.not_gt]

namespace Fintype

variable {V α R : Type*} [Fintype V] [LinearOrder V] [CommSemiring R] [Fintype α]

/-- The sum over the arrays with diagonal `c` of a product over the dyads is the product over the
dyads of the sums over the values of one dyad. -/
theorem sum_prod_dyads (c : α) [Fintype {x : V → V → α // ∀ i, x i i = c}]
    (f : V → V → α → α → R) :
    ∑ y : {x : V → V → α // ∀ i, x i i = c}, ∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i) =
      ∏ i, ∏ j with i < j, ∑ p : α × α, f i j p.1 p.2 := by
  classical
  rw [prod_lt_eq_prod_subtype, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.dyads V c) _ _ fun y ↦ ?_
  rw [prod_lt_eq_prod_subtype]
  rfl

/-- If the dyads are independent, with the probability function `f i j` for the dyad `i < j`, a
statistic of one dyad has the expected value that it has under the law of that dyad. -/
theorem sum_prod_dyads_mul (c : α) [Fintype {x : V → V → α // ∀ i, x i i = c}]
    {f : V → V → α → α → R} (hf : ∀ i j, i < j → ∑ p : α × α, f i j p.1 p.2 = 1) {i j : V}
    (hij : i < j) (g : α → α → R) :
    ∑ y : {x : V → V → α // ∀ i, x i i = c},
        (∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i)) * g (y.1 i j) (y.1 j i) =
      ∑ p : α × α, f i j p.1 p.2 * g p.1 p.2 := by
  classical
  have h1 : ∀ h : V → V → R, (∀ i' j', i' < j' → (i', j') ≠ (i, j) → h i' j' = 1) →
      ∏ i, ∏ j with i < j, h i j = h i j := by
    intro h hh
    rw [prod_lt_eq_prod_subtype, Fintype.prod_eq_single ⟨(i, j), hij⟩]
    exact fun e he ↦ hh _ _ e.2 fun h' ↦ he (Subtype.ext h')
  let f' : V → V → α → α → R := fun i' j' a a' ↦
    f i' j' a a' * if (i', j') = (i, j) then g a a' else 1
  have h2 := sum_prod_dyads c f'
  rw [h1 _ fun i' j' hlt hne ↦ by simp only [f', ite_eq_right hne, mul_one, hf i' j' hlt]] at h2
  simp only [f', ite_true] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [prod_mul_distrib]
  rw [h1 (fun i' j' ↦ if (i', j') = (i, j) then g (y.1 i' j') (y.1 j' i') else 1)
    fun i' j' _ hne ↦ ite_eq_right hne, ite_eq_left rfl]

end Fintype
