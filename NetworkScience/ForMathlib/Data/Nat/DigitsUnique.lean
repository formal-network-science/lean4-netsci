module

public import Mathlib.Algebra.BigOperators.Fin

/-! # The digits of a number in a base are unique

`Nat.eq_of_sum_mul_pow_eq`: a sum of the first powers of `b` with coefficients less than `b`
determines the coefficients. Mathlib has this for lists of digits (`Nat.ofDigits_inj_of_len_eq`) and
as an equivalence between the functions `Fin M → Fin b` and `Fin (b ^ M)` (`finFunctionFinEquiv`),
from which this statement follows. -/

@[expose] public section

/-- The digits of a number in the base `b` are unique. -/
theorem Nat.eq_of_sum_mul_pow_eq {b M : ℕ} {c c' : ℕ → ℕ} (hc : ∀ i < M, c i < b)
    (hc' : ∀ i < M, c' i < b)
    (h : ∑ i ∈ Finset.range M, c i * b ^ i = ∑ i ∈ Finset.range M, c' i * b ^ i) :
    ∀ i < M, c i = c' i := by
  intro i hi
  rw [Finset.sum_range, Finset.sum_range] at h
  have key : (fun i : Fin M => (⟨c i, hc i i.2⟩ : Fin b)) = fun i => ⟨c' i, hc' i i.2⟩ :=
    finFunctionFinEquiv.injective (Fin.ext h)
  exact congrArg Fin.val (congrFun key ⟨i, hi⟩)
