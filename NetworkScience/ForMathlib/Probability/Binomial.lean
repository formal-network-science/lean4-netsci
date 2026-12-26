module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Polynomial.Bernstein

/-! # The variance of a binomial variable

Mathlib has the mean of a real variable with the law `Bin(ℝ, n, p)`
(`ProbabilityTheory.integral_of_hasLaw_binomial`). This file has its variance `n p (1 - p)`
(`ProbabilityTheory.variance_of_hasLaw_binomial`), which is the variance of the Bernstein
polynomials, and both moments for a variable with values in `ℕ` and the law `Bin(n, p)`
(`ProbabilityTheory.HasLaw.integral_binomial` and `ProbabilityTheory.HasLaw.variance_binomial`). -/

@[expose] public section

open MeasureTheory unitInterval

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {p : I}

/-- The variance of a binomial variable with parameters `n` and `p` is `n p (1 - p)`. -/
theorem variance_of_hasLaw_binomial {X : Ω → ℝ} (hX : HasLaw X Bin(ℝ, n, p) P) :
    Var[X; P] = n * p * (1 - p) := by
  have h1 : Var[X; P] = ∫ x, (x - n * p) ^ 2 ∂Bin(ℝ, n, p) := by
    rw [variance_eq_integral hX.aemeasurable, integral_of_hasLaw_binomial hX, mul_comm (p : ℝ)]
    exact hX.integral_comp (f := fun x ↦ (x - n * p) ^ 2) (by fun_prop)
  have h2 := congrArg (Polynomial.eval (p : ℝ)) (bernsteinPolynomial.variance ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one] at h2
  rw [h1, integral_map_cast_binomial, ← h2, Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul]
  ring

variable {X : Ω → ℕ}

/-- A binomial variable with values in `ℕ`, as a real variable. -/
theorem HasLaw.natCast_binomial (hX : HasLaw X Bin(n, p) P) :
    HasLaw (fun ω ↦ (X ω : ℝ)) Bin(ℝ, n, p) P :=
  (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (P := Bin(n, p)) (by fun_prop)).comp hX

/-- The mean of a binomial variable with values in `ℕ`. -/
theorem HasLaw.integral_binomial (hX : HasLaw X Bin(n, p) P) :
    P[fun ω ↦ (X ω : ℝ)] = (n : ℝ) * p := by
  rw [integral_of_hasLaw_binomial hX.natCast_binomial, mul_comm]

/-- The variance of a binomial variable with values in `ℕ`. -/
theorem HasLaw.variance_binomial (hX : HasLaw X Bin(n, p) P) :
    Var[fun ω ↦ (X ω : ℝ); P] = n * p * (1 - p) :=
  variance_of_hasLaw_binomial hX.natCast_binomial

end ProbabilityTheory
