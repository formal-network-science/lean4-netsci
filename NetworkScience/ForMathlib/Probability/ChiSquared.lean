module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.ComplexMGF

/-! # The chi-squared law

The sum of the squares of `n` independent standard normal variables has the gamma law of shape
`n / 2` and rate `1 / 2`, the chi-squared law with `n` degrees of freedom.

* `MeasureTheory.Measure.ext_of_mgf_id_eq`: a law on the real line with a moment-generating function
  that is finite near 0 is determined by it.
* `ProbabilityTheory.mgf_id_gammaMeasure`: the moment-generating function of a gamma law.
* `ProbabilityTheory.pi_gaussianReal_map_sum_sq`: the sum of the squares of independent standard
  normal variables.
* `ProbabilityTheory.gaussianReal_map_sq`: the square of one standard normal variable. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set

/-- A probability measure and a finite measure on the real line with the same moment-generating
function are equal, if the function is finite in a neighborhood of 0. -/
theorem MeasureTheory.Measure.ext_of_mgf_id_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] (h0 : 0 ∈ interior (integrableExpSet id μ)) (h : mgf id μ = mgf id ν) :
    μ = ν := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact eqOn_complexMGF_of_mgf h (by simpa using h0)

namespace ProbabilityTheory

/-! ### The moment-generating function of a gamma law -/

section Gamma

variable {a r : ℝ}

/-- The integral of a function for a gamma law, as an integral over the positive half-line. -/
private lemma integral_gammaMeasure (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r =
      ∫ x in Ioi 0, r ^ a / Gamma a * (x ^ (a - 1) * exp (-(r * x)) * f x) := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (by unfold gammaPDF; fun_prop)
    (by simp [gammaPDF]), ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), gammaPDFReal, smul_eq_mul]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h.not_ge, h.not_gt]
  · simp only [h.le, ite_true, indicator_of_mem (mem_Ioi.2 h)]
    ring

/-- The moment-generating function of the gamma law of shape `a` and rate `r` is `(r / (r - t)) ^ a`
for `t < r`. -/
theorem mgf_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have hrt : 0 < r - t := sub_pos.2 ht
  have h (x : ℝ) : x ^ (a - 1) * exp (-(r * x)) * exp (t * id x) =
      x ^ (a - 1) * exp (-((r - t) * x)) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    simp only [id]
    ring
  rw [mgf, integral_gammaMeasure ha hr]
  simp only [h]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha hrt, div_rpow hr.le hrt.le,
    one_div, inv_rpow hrt.le]
  have := (Gamma_pos_of_pos ha).ne'
  field_simp

/-- The moment-generating function of the gamma law of rate `r` is infinite at `t ≥ r`, where its
value is 0 by convention. -/
theorem mgf_id_gammaMeasure_of_le (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : r ≤ t) :
    mgf id (gammaMeasure a r) t = 0 := by
  rw [mgf, integral_gammaMeasure ha hr, integral_const_mul]
  refine mul_eq_zero_of_right _ (integral_undef fun h ↦ not_integrableOn_Ioi_rpow (a - 1) ?_)
  refine Integrable.mono' h (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [norm_of_nonneg (by positivity), mul_assoc, ← exp_add]
  refine le_mul_of_one_le_right (by positivity) (one_le_exp ?_)
  simp only [id]
  nlinarith

end Gamma

/-! ### Sums of squares of independent standard normal variables -/

/-- The moment-generating function of the square of a standard normal variable is
`(1 - 2 t) ^ (- 1 / 2)` for `t < 1 / 2`. Otherwise it is infinite, and its value is 0 by convention,
as is that of the square root. -/
theorem integral_exp_mul_sq_gaussianReal (t : ℝ) :
    ∫ x, exp (t * x ^ 2) ∂gaussianReal 0 1 = √(1 / 2 / (1 / 2 - t)) := by
  have h (x : ℝ) : gaussianPDFReal 0 1 x • exp (t * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(1 / 2 - t) * x ^ 2) := by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [h]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  field_simp

variable {ι : Type*} [Fintype ι]

/-- **The chi-squared law**: the sum of the squares of `n` independent standard normal variables,
`n` positive, has the gamma law of shape `n / 2` and rate `1 / 2`. -/
theorem pi_gaussianReal_map_sum_sq [Nonempty ι] :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i ^ 2) =
      gammaMeasure (Fintype.card ι / 2) (1 / 2) := by
  have ha : (0 : ℝ) < Fintype.card ι / 2 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have := isProbabilityMeasure_gammaMeasure ha one_half_pos
  have hm : Measurable fun x : ι → ℝ ↦ ∑ i, x i ^ 2 := Finset.measurable_sum _ (by fun_prop)
  have hmgf : mgf id (gammaMeasure (Fintype.card ι / 2) (1 / 2)) =
      mgf id ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i ^ 2)) := by
    ext t
    rw [mgf_id_map hm.aemeasurable]
    unfold mgf
    simp only [Finset.mul_sum, exp_sum]
    rw [← mgf, integral_fintype_prod_eq_pow (fun x : ℝ ↦ exp (t * x ^ 2)),
      integral_exp_mul_sq_gaussianReal]
    rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [mgf_id_gammaMeasure ha one_half_pos ht, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul]
      · congr 1
        ring
      · have := sub_pos.2 ht
        positivity
    · rw [mgf_id_gammaMeasure_of_le ha one_half_pos ht, sqrt_eq_zero_of_nonpos, zero_pow]
      · exact Fintype.card_ne_zero
      · exact div_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 ht)
  refine (Measure.ext_of_mgf_id_eq ?_ hmgf).symm
  rw [mem_interior]
  refine ⟨Iio (1 / 2), fun t ht ↦ ?_, isOpen_Iio, by norm_num⟩
  by_contra h
  have h1 := integral_undef h
  have h2 := mgf_id_gammaMeasure ha one_half_pos ht
  rw [mgf, h1] at h2
  have : 0 < 1 / 2 - t := sub_pos.2 ht
  have : 0 < (1 / 2 / (1 / 2 - t)) ^ ((Fintype.card ι : ℝ) / 2) := by positivity
  exact this.ne h2

/-- The square of a standard normal variable has the chi-squared law with one degree of freedom. -/
theorem gaussianReal_map_sq :
    (gaussianReal 0 1).map (fun x ↦ x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  have h := pi_gaussianReal_map_sum_sq (ι := Unit)
  have h1 := (measurePreserving_funUnique (gaussianReal 0 1) Unit).map_eq
  rw [Fintype.card_unit, Nat.cast_one] at h
  rw [← h]
  conv_lhs => rw [← h1]
  rw [Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  congr 1
  funext x
  simp

end ProbabilityTheory
