module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-! # Generalized iterative scaling

The iterative scaling of J. N. Darroch and D. Ratcliff (Ann. Math. Statist. 43 (1972), 1470–1480),
applied cyclically to several sets of linear constraints, for a nonnegative solution `y` of the
constraints. Their paper assumes that `y` is positive. Without this hypothesis the iterates still
converge to a solution of the constraints, which is a limit of members of the log-linear family of
the start, and some of its entries may be zero.

A set of constraints is a matrix `A m : κ m → ι → ℝ` with nonnegative entries and columns that add
up to 1. The step for the set `m` multiplies the entry `i` of `q` by
`∏ r, ((∑ j, A m r j * y j) / d m q r) ^ A m r i`. In the original algorithm the denominators are
the current values `∑ i, A m r i * q i` of the constraints. They may be larger, as long as their sum
is at most the total of `y`, except for one set `m₀` of the cycle.

The proof follows the divergence `∑ i, u i * log (u i / q i)` of a solution `u` from the iterates
`q`. A step decreases it, and the decrease bounds the distance between the denominators and the
values of the constraints at `u`. So the denominators approach these values, consecutive iterates
approach each other, and every cluster point of the iterates is a solution. The divergence of a
cluster point from the iterates decreases to zero, so the iterates converge to it
(`exists_tendsto_of_step`).

When `y` is positive, the limit is a positive member of the log-linear family of the start. In
general, `y` is approximated by positive vectors. The members of the family that belong to them tend
to the same limit along a subsequence, by the uniqueness of the limit under the constraints
(`exists_tendsto`).

Darroch and Ratcliff bound the decrease of the divergence by a quadratic form, and conclude by the
uniqueness of the solution that has the form of the family, which every cluster point is. A cluster
point with zeros need not have this form, so the end of the argument here is the divergence of the
cluster point itself. -/

@[expose] public section

namespace GeneralizedIterativeScaling

open Finset Filter Topology

variable {ι : Type*} [Fintype ι] {k : ℕ} {κ : Fin k → Type*} [∀ m, Fintype (κ m)]

/-- The hypotheses on the sets of constraints `A m`, on the denominators `d` and on the solution
`y`. -/
structure IsScheme (A : (m : Fin k) → κ m → ι → ℝ) (d : (m : Fin k) → (ι → ℝ) → κ m → ℝ)
    (y : ι → ℝ) (m₀ : Fin k) : Prop where
  nonneg : ∀ m r i, 0 ≤ A m r i
  sum_eq_one : ∀ m i, ∑ r, A m r i = 1
  solution_nonneg : ∀ i, 0 ≤ y i
  le_denominator : ∀ m q, (∀ i, 0 ≤ q i) → ∑ i, q i ≤ ∑ i, y i →
    ∀ r, ∑ i, A m r i * q i ≤ d m q r
  sum_denominator_le : ∀ m q, (∀ i, 0 ≤ q i) → ∑ i, q i ≤ ∑ i, y i → ∑ r, d m q r ≤ ∑ i, y i
  denominator_eq : ∀ q r, d m₀ q r = ∑ i, A m₀ r i * q i

/-- The scaling step for one set of constraints. -/
noncomputable def step {ν : Type*} [Fintype ν] (A : ν → ι → ℝ) (d : (ι → ℝ) → ν → ℝ)
    (y q : ι → ℝ) : ι → ℝ :=
  fun i ↦ q i * ∏ r, ((∑ j, A r j * y j) / d q r) ^ A r i

/-- One cycle of the algorithm: the steps for the sets `0, 1, …, k - 1`, in this order. -/
noncomputable def cycle (A : (m : Fin k) → κ m → ι → ℝ) (d : (m : Fin k) → (ι → ℝ) → κ m → ℝ)
    (y q : ι → ℝ) : ι → ℝ :=
  (List.finRange k).foldl (fun q m ↦ step (A m) (d m) y q) q

variable {A : (m : Fin k) → κ m → ι → ℝ} {d : (m : Fin k) → (ι → ℝ) → κ m → ℝ} {y : ι → ℝ}
  {m₀ : Fin k}

/-! ### The divergence -/

/-- The divergence `∑ i, u i * log (u i / q i)`, written with a difference of logarithms. A term
with `u i = 0` is zero. -/
private noncomputable def divergence (u q : ι → ℝ) : ℝ :=
  ∑ i, u i * (Real.log (u i) - Real.log (q i))

/-- The inequality `log x ≤ x - 1` at `x = √(b / a)`. -/
private theorem sq_sqrt_sub_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) :
    (√a - √b) ^ 2 + (a - b) ≤ a * (Real.log a - Real.log b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.sq_sqrt hb]
  · have hb' : 0 < b := lt_of_le_of_ne hb fun h ↦ ha'.ne' (hab h.symm)
    have h1 : Real.log (√b / √a) ≤ √b / √a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hb, Real.log_sqrt ha] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a)
    have h3 : a * (√b / √a) = √a * √b := by
      nth_rw 1 [← Real.mul_self_sqrt ha]
      field_simp
    linarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sub_sq (√a) (√b)]

/-- The divergence of `u` from `q` is at least a sum of squares and the difference of the totals. -/
private theorem sum_sq_add_le_divergence {u q : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hq : ∀ i, 0 ≤ q i)
    (huq : ∀ i, q i = 0 → u i = 0) :
    ∑ i, (√(u i) - √(q i)) ^ 2 + (∑ i, u i - ∑ i, q i) ≤ divergence u q := by
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ sq_sqrt_sub_add_le (hu i) (hq i) (huq i)

/-- The divergence of `u` from `q` tends to zero when `q` tends to `u`. -/
private theorem tendsto_divergence_zero {α : Type*} {l : Filter α} {q : α → ι → ℝ} {u : ι → ℝ}
    (h : Tendsto q l (𝓝 u)) : Tendsto (fun n ↦ divergence u (q n)) l (𝓝 0) := by
  have : ∀ i, Tendsto (fun n ↦ u i * (Real.log (u i) - Real.log (q n i))) l (𝓝 0) := by
    intro i
    by_cases hi : u i = 0
    · simpa [hi] using tendsto_const_nhds
    · simpa using ((tendsto_pi_nhds.1 h i).log hi).const_sub (Real.log (u i)) |>.const_mul (u i)
  simpa [divergence] using tendsto_finsetSum univ fun i _ ↦ this i

/-- Nonnegative numbers `b` tend to `a` when the squares of the differences of the roots tend to
zero. -/
private theorem tendsto_of_sq_sqrt_sub_le {α : Type*} {l : Filter α} {a : ℝ} {b c : α → ℝ}
    (ha : 0 ≤ a) (hb : ∀ n, 0 ≤ b n) (hbc : ∀ᶠ n in l, (√a - √(b n)) ^ 2 ≤ c n)
    (hc : Tendsto c l (𝓝 0)) : Tendsto b l (𝓝 a) := by
  have h1 : Tendsto (fun n ↦ (√a - √(b n)) ^ 2) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ sq_nonneg _) hbc hc
  have h2 : Tendsto (fun n ↦ √a - √(b n)) l (𝓝 0) := by
    refine tendsto_zero_iff_abs_tendsto_zero _ |>.2 ?_
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h1.sqrt
  have h3 : Tendsto (fun n ↦ √(b n)) l (𝓝 (√a)) := by
    simpa using h2.const_sub (√a)
  simpa [Real.sq_sqrt ha, Real.sq_sqrt (hb _)] using h3.pow 2

/-- When the divergence of `u` from `q` tends to zero and the totals are at most that of `u`, `q`
tends to `u`. -/
private theorem tendsto_of_divergence {α : Type*} {l : Filter α} {q : α → ι → ℝ} {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hq : ∀ n i, 0 ≤ q n i) (huq : ∀ n i, q n i = 0 → u i = 0)
    (hsum : ∀ n, ∑ i, q n i ≤ ∑ i, u i) (h : Tendsto (fun n ↦ divergence u (q n)) l (𝓝 0)) :
    Tendsto q l (𝓝 u) := by
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  refine tendsto_of_sq_sqrt_sub_le (hu i) (fun n ↦ hq n i) (Eventually.of_forall fun n ↦ ?_) h
  have h2 := sum_sq_add_le_divergence hu (hq n) (huq n)
  have h3 := single_le_sum (f := fun i ↦ (√(u i) - √(q n i)) ^ 2)
    (fun i _ ↦ sq_nonneg _) (mem_univ i)
  linarith [hsum n]

/-! ### One step -/

/-- The rows of a set of constraints add up to the total. -/
private theorem IsScheme.sum_rows (h : IsScheme A d y m₀) (m : Fin k) (z : ι → ℝ) :
    ∑ r, ∑ i, A m r i * z i = ∑ i, z i := by
  rw [sum_comm]
  simp only [← sum_mul, h.sum_eq_one, one_mul]

private theorem IsScheme.row_nonneg (h : IsScheme A d y m₀) (m : Fin k) (r : κ m) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i) : 0 ≤ ∑ i, A m r i * z i :=
  sum_nonneg fun i _ ↦ mul_nonneg (h.nonneg m r i) (hz i)

/-- An entry at which a constraint with value zero has a nonzero coefficient vanishes in every
nonnegative solution. -/
private theorem IsScheme.eq_zero_of_row (h : IsScheme A d y m₀) {m : Fin k} {r : κ m} {i : ι}
    {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hA : A m r i ≠ 0) (h0 : ∑ j, A m r j * z j = 0) :
    z i = 0 := by
  have := (sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (h.nonneg m r j) (hz j)).1 h0 i
    (mem_univ i)
  exact (mul_eq_zero.1 this).resolve_left hA

section Step

variable {q : ι → ℝ}

private theorem IsScheme.denominator_nonneg (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) (m : Fin k) (r : κ m) : 0 ≤ d m q r :=
  (h.row_nonneg m r hq).trans (h.le_denominator m q hq hsum r)

private theorem IsScheme.denominator_pos (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) {m : Fin k} {r : κ m} {i : ι} (hA : A m r i ≠ 0) (hi : q i ≠ 0) :
    0 < d m q r := by
  refine lt_of_lt_of_le ?_ (h.le_denominator m q hq hsum r)
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j ↦ A m r j * q j)
    (fun j _ ↦ mul_nonneg (h.nonneg m r j) (hq j)) (mem_univ i))
  exact mul_pos ((h.nonneg m r i).lt_of_ne' hA) ((hq i).lt_of_ne' hi)

private theorem IsScheme.ratio_nonneg (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) (m : Fin k) (r : κ m) :
    0 ≤ (∑ j, A m r j * y j) / d m q r :=
  div_nonneg (h.row_nonneg m r h.solution_nonneg) (h.denominator_nonneg hq hsum m r)

/-- A step from a nonnegative `q`, with total at most that of the solution, has nonnegative
entries. -/
theorem IsScheme.step_nonneg (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) (m : Fin k) (i : ι) : 0 ≤ step (A m) (d m) y q i :=
  mul_nonneg (hq i) (prod_nonneg fun r _ ↦ Real.rpow_nonneg (h.ratio_nonneg hq hsum m r) _)

/-- When `q` is nonnegative and its total is at most that of the solution, so is the total after a
step, by the inequality between the weighted geometric and arithmetic means. -/
theorem IsScheme.sum_step_le (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) (m : Fin k) : ∑ i, step (A m) (d m) y q i ≤ ∑ i, y i := by
  calc ∑ i, step (A m) (d m) y q i
      ≤ ∑ i, q i * ∑ r, A m r i * ((∑ j, A m r j * y j) / d m q r) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Real.geom_mean_le_arith_mean_weighted univ (fun r ↦ A m r i) _
            (fun r _ ↦ h.nonneg m r i) (h.sum_eq_one m i) fun r _ ↦ h.ratio_nonneg hq hsum m r)
          (hq i)
    _ = ∑ r, (∑ j, A m r j * y j) / d m q r * ∑ i, A m r i * q i := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun r _ ↦ sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ r, ∑ j, A m r j * y j := by
        refine sum_le_sum fun r _ ↦ ?_
        have h1 := h.row_nonneg m r h.solution_nonneg
        rcases (h.denominator_nonneg hq hsum m r).eq_or_lt with h0 | h0
        · simpa [← h0] using h1
        · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
          exact mul_le_mul_of_nonneg_left (h.le_denominator m q hq hsum r) h1
    _ = ∑ i, y i := h.sum_rows m y

/-- An entry that becomes zero in a step has a nonzero coefficient in a constraint with value
zero. -/
private theorem IsScheme.exists_of_step_eq_zero (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) {m : Fin k} {i : ι} (hi : q i ≠ 0)
    (h0 : step (A m) (d m) y q i = 0) : ∃ r, A m r i ≠ 0 ∧ ∑ j, A m r j * y j = 0 := by
  obtain ⟨r, -, hr⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hi)
  obtain ⟨h1, h2⟩ := (Real.rpow_eq_zero_iff_of_nonneg (h.ratio_nonneg hq hsum m r)).1 hr
  exact ⟨r, h2, (div_eq_zero_iff.1 h1).resolve_right (h.denominator_pos hq hsum h2 hi).ne'⟩

/-- The logarithm of an entry after a step. -/
private theorem log_step {m : Fin k} {i : ι} (hi : step (A m) (d m) y q i ≠ 0)
    (hr : ∀ r, 0 ≤ (∑ j, A m r j * y j) / d m q r) :
    Real.log (step (A m) (d m) y q i) =
      Real.log (q i) + ∑ r, A m r i * Real.log ((∑ j, A m r j * y j) / d m q r) := by
  have h1 : q i ≠ 0 := left_ne_zero_of_mul hi
  have h2 : ∏ r, ((∑ j, A m r j * y j) / d m q r) ^ A m r i ≠ 0 := right_ne_zero_of_mul hi
  have h3 := fun r ↦ prod_ne_zero_iff.1 h2 r (mem_univ r)
  rw [step, Real.log_mul h1 h2, Real.log_prod fun r _ ↦ h3 r]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hA : A m r i = 0
  · simp [hA]
  · refine Real.log_rpow ((hr r).lt_of_ne' fun h0 ↦ h3 r ?_) _
    rw [h0, Real.zero_rpow hA]

/-- A step brings `q` closer to every nonnegative solution `u` of the constraints: the divergence
decreases by at least the sum of the squares of the differences between the roots of the values of
the constraints and the roots of the denominators. -/
private theorem IsScheme.divergence_step_add_le (h : IsScheme A d y m₀) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, q i ≤ ∑ i, y i) (m : Fin k) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hrow : ∀ r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) (huq : ∀ i, q i = 0 → u i = 0) :
    divergence u (step (A m) (d m) y q) + ∑ r, (√(∑ j, A m r j * y j) - √(d m q r)) ^ 2 ≤
      divergence u q := by
  have h1 : ∀ i, u i * (Real.log (u i) - Real.log (q i)) -
      u i * (Real.log (u i) - Real.log (step (A m) (d m) y q i)) =
      ∑ r, A m r i * u i * Real.log ((∑ j, A m r j * y j) / d m q r) := by
    intro i
    by_cases hi : u i = 0
    · simp [hi]
    · have h2 : step (A m) (d m) y q i ≠ 0 := by
        intro h0
        obtain ⟨r, hr, hr0⟩ := h.exists_of_step_eq_zero hq hsum (fun h3 ↦ hi (huq i h3)) h0
        exact hi (h.eq_zero_of_row hu hr (by rw [hrow, hr0]))
      rw [log_step h2 (h.ratio_nonneg hq hsum m), ← mul_sub, sub_sub_sub_cancel_left,
        add_sub_cancel_left, mul_sum]
      exact sum_congr rfl fun r _ ↦ by ring
  have h2 : divergence u q - divergence u (step (A m) (d m) y q) =
      ∑ r, (∑ j, A m r j * y j) * Real.log ((∑ j, A m r j * y j) / d m q r) := by
    rw [divergence, divergence, ← sum_sub_distrib, sum_congr rfl fun i _ ↦ h1 i, sum_comm]
    exact sum_congr rfl fun r _ ↦ by rw [← sum_mul, hrow]
  have h3 : ∀ r, (√(∑ j, A m r j * y j) - √(d m q r)) ^ 2 +
      ((∑ j, A m r j * y j) - d m q r) ≤
      (∑ j, A m r j * y j) * Real.log ((∑ j, A m r j * y j) / d m q r) := by
    intro r
    have h4 : d m q r = 0 → ∑ j, A m r j * y j = 0 := by
      intro h0
      rw [← hrow]
      refine sum_eq_zero fun i _ ↦ ?_
      by_contra h5
      exact (h.denominator_pos hq hsum (left_ne_zero_of_mul h5)
        fun h6 ↦ right_ne_zero_of_mul h5 (huq i h6)).ne' h0
    have h5 := sq_sqrt_sub_add_le (h.row_nonneg m r h.solution_nonneg)
      (h.denominator_nonneg hq hsum m r) h4
    by_cases h6 : ∑ j, A m r j * y j = 0
    · simpa [h6] using h5
    · rwa [Real.log_div h6 fun h7 ↦ h6 (h4 h7)]
  have h4 := sum_le_sum fun r (_ : r ∈ univ) ↦ h3 r
  rw [sum_add_distrib, sum_sub_distrib, h.sum_rows m y, ← h2] at h4
  linarith [h.sum_denominator_le m q hq hsum]

end Step

/-! ### Sequences of steps -/

/-- A sequence `Q` of steps from a positive start, for the sets of constraints `σ 0, σ 1, …`. Every
set occurs among any `J` consecutive ones. -/
private structure IsRun (A : (m : Fin k) → κ m → ι → ℝ) (d : (m : Fin k) → (ι → ℝ) → κ m → ℝ)
    (y : ι → ℝ) (σ : ℕ → Fin k) (J : ℕ) (Q : ℕ → ι → ℝ) : Prop where
  pos : ∀ i, 0 < Q 0 i
  sum_le : ∑ i, Q 0 i ≤ ∑ i, y i
  succ : ∀ n, Q (n + 1) = step (A (σ n)) (d (σ n)) y (Q n)
  visits : ∀ m n, ∃ j < J, σ (n + j) = m

/-- A sequence with increments that tend to zero converges when it does so along the times `n` with
`σ n = m`, which recur within `J` steps. -/
private theorem tendsto_of_visits {σ : ℕ → Fin k} {J : ℕ} {m : Fin k}
    (hσ : ∀ n, ∃ j < J, σ (n + j) = m) {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto (fun n ↦ f (n + 1) - f n) atTop (𝓝 0))
    (h : Tendsto f (atTop ⊓ 𝓟 {n | σ n = m}) (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  have h1 : ∀ j, Tendsto (fun n ↦ f (n + j) - f n) atTop (𝓝 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simpa [Function.comp_def, add_assoc] using (hf.comp (tendsto_add_atTop_nat j)).add ih
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have h2 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range J, dist (f (n + j) - f n) 0 < ε / 2 :=
    (eventually_all_finset _).2 fun j _ ↦ Metric.tendsto_nhds.1 (h1 j) _ (half_pos hε)
  have h3 : ∀ᶠ n in atTop, σ n = m → dist (f n) a < ε / 2 :=
    eventually_inf_principal.1 (Metric.tendsto_nhds.1 h _ (half_pos hε))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h3
  filter_upwards [h2, eventually_ge_atTop n₀] with n hn hn'
  obtain ⟨j, hj, hm⟩ := hσ n
  have h4 := hn j (Finset.mem_range.2 hj)
  have h5 := hn₀ (n + j) (by omega) hm
  rw [Real.dist_eq, abs_lt] at h4 h5 ⊢
  constructor <;> linarith

section Run

variable {σ : ℕ → Fin k} {J : ℕ} {Q : ℕ → ι → ℝ}

private theorem IsRun.nonneg_and_sum_le (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) (n : ℕ) :
    (∀ i, 0 ≤ Q n i) ∧ ∑ i, Q n i ≤ ∑ i, y i := by
  induction n with
  | zero => exact ⟨fun i ↦ (hQ.pos i).le, hQ.sum_le⟩
  | succ n ih =>
    rw [hQ.succ]
    exact ⟨h.step_nonneg ih.1 ih.2 _, h.sum_step_le ih.1 ih.2 _⟩

/-- An entry of an iterate is zero only if it has a nonzero coefficient in a constraint with value
zero. -/
private theorem IsRun.exists_of_eq_zero (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) {n : ℕ}
    {i : ι} (hi : Q n i = 0) : ∃ m r, A m r i ≠ 0 ∧ ∑ j, A m r j * y j = 0 := by
  induction n with
  | zero => exact absurd hi (hQ.pos i).ne'
  | succ n ih =>
    by_cases h0 : Q n i = 0
    · exact ih h0
    · obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
      rw [hQ.succ] at hi
      exact ⟨σ n, h.exists_of_step_eq_zero h1 h2 h0 hi⟩

/-- An entry of an iterate is zero only if it vanishes in every nonnegative solution. -/
private theorem IsRun.eq_zero (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) {n : ℕ} {i : ι}
    (hi : Q n i = 0) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hrow : ∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) : u i = 0 := by
  obtain ⟨m, r, hA, h0⟩ := hQ.exists_of_eq_zero h hi
  exact h.eq_zero_of_row hu hA (by rw [hrow, h0])

/-- An entry with a nonzero coefficient in a constraint with value zero is eventually zero. -/
private theorem IsRun.eventually_eq_zero (hQ : IsRun A d y σ J Q) {i : ι} {m : Fin k} {r : κ m}
    (hA : A m r i ≠ 0) (h0 : ∑ j, A m r j * y j = 0) : ∀ᶠ n in atTop, Q n i = 0 := by
  obtain ⟨j, -, hj⟩ := hQ.visits m 0
  refine eventually_atTop.2 ⟨0 + j + 1, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hQ.succ, hj]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ r) (by simp [h0, Real.zero_rpow hA]))
  | succ n _ ih => rw [hQ.succ, step, ih, zero_mul]

/-- The sum `∑ i, w i * log (Q n i)` is constant when the constraints annihilate `w` and `w` is zero
at the entries that may become zero. -/
private theorem IsRun.sum_mul_log (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) {w : ι → ℝ}
    (hw : ∀ m r, ∑ i, A m r i * w i = 0) (hw' : ∀ n i, Q n i = 0 → w i = 0) (n : ℕ) :
    ∑ i, w i * Real.log (Q n i) = ∑ i, w i * Real.log (Q 0 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
    have h3 : ∀ i, w i * Real.log (Q (n + 1) i) = w i * Real.log (Q n i) +
        ∑ r, A (σ n) r i * w i *
          Real.log ((∑ j, A (σ n) r j * y j) / d (σ n) (Q n) r) := by
      intro i
      by_cases hi : w i = 0
      · simp [hi]
      · have h4 : Q (n + 1) i ≠ 0 := fun h5 ↦ hi (hw' _ i h5)
        rw [hQ.succ] at h4 ⊢
        rw [log_step h4 (h.ratio_nonneg h1 h2 _), mul_add, mul_sum]
        congr 1
        exact sum_congr rfl fun r _ ↦ by ring
    rw [sum_congr rfl fun i _ ↦ h3 i, sum_add_distrib, ih, sum_comm, add_eq_left]
    exact sum_eq_zero fun r _ ↦ by rw [← sum_mul, hw, zero_mul]

/-- The divergence of a nonnegative solution from the iterates decreases. -/
private theorem IsRun.divergence_add_le (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hrow : ∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i)
    (n : ℕ) : divergence u (Q (n + 1)) +
      ∑ r, (√(∑ j, A (σ n) r j * y j) - √(d (σ n) (Q n) r)) ^ 2 ≤ divergence u (Q n) := by
  obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
  rw [hQ.succ]
  exact h.divergence_step_add_le h1 h2 _ hu (hrow _) fun i hi ↦ hQ.eq_zero h hi hu hrow

private theorem IsRun.antitone_divergence (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hrow : ∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) :
    Antitone fun n ↦ divergence u (Q n) := by
  refine antitone_nat_of_succ_le fun n ↦ le_trans ?_ (hQ.divergence_add_le h hu hrow n)
  exact le_add_of_nonneg_right (sum_nonneg fun r _ ↦ sq_nonneg _)

/-- The denominators approach the values of the constraints. -/
private theorem IsRun.tendsto_denominator (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q)
    (m : Fin k) (r : κ m) : Tendsto (fun n ↦ d m (Q n) r) (atTop ⊓ 𝓟 {n | σ n = m})
      (𝓝 (∑ j, A m r j * y j)) := by
  have h1 : BddBelow (Set.range fun n ↦ divergence y (Q n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
    have h3 := sum_sq_add_le_divergence h.solution_nonneg h1 fun i hi ↦
      hQ.eq_zero h hi h.solution_nonneg fun _ _ ↦ rfl
    have h4 : 0 ≤ ∑ i, (√(y i) - √(Q n i)) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    simp only
    linarith
  have h2 := tendsto_atTop_ciInf (hQ.antitone_divergence h h.solution_nonneg fun _ _ ↦ rfl) h1
  have h3 : Tendsto (fun n ↦ divergence y (Q n) - divergence y (Q (n + 1))) atTop (𝓝 0) := by
    simpa using h2.sub ((tendsto_add_atTop_iff_nat 1).2 h2)
  refine tendsto_of_sq_sqrt_sub_le (h.row_nonneg m r h.solution_nonneg) (fun n ↦ ?_) ?_
    (h3.mono_left inf_le_left)
  · obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
    exact h.denominator_nonneg h1 h2 m r
  · refine eventually_inf_principal.2 (Eventually.of_forall fun n hn ↦ ?_)
    obtain rfl : σ n = m := hn
    have h4 := hQ.divergence_add_le h h.solution_nonneg (fun _ _ ↦ rfl) n
    have h5 := single_le_sum
      (f := fun r ↦ (√(∑ j, A (σ n) r j * y j) - √(d (σ n) (Q n) r)) ^ 2)
      (fun r _ ↦ sq_nonneg _) (mem_univ r)
    linarith

/-- Consecutive iterates approach each other. -/
private theorem IsRun.tendsto_succ_sub (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) (i : ι) :
    Tendsto (fun n ↦ Q (n + 1) i - Q n i) atTop (𝓝 0) := by
  by_cases hi : ∃ m r, A m r i ≠ 0 ∧ ∑ j, A m r j * y j = 0
  · obtain ⟨m, r, hA, h0⟩ := hi
    have h1 := hQ.eventually_eq_zero hA h0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1, (tendsto_add_atTop_nat 1).eventually h1] with n h2 h3
    rw [h2, h3, sub_zero]
  · push Not at hi
    have h1 : ∀ m, Tendsto (fun n ↦ Q (n + 1) i - Q n i) (atTop ⊓ 𝓟 {n | σ n = m}) (𝓝 0) := by
      intro m
      have h2 : Tendsto (fun n ↦ ∏ r, ((∑ j, A m r j * y j) / d m (Q n) r) ^ A m r i)
          (atTop ⊓ 𝓟 {n | σ n = m}) (𝓝 1) := by
        rw [← prod_const_one (s := (univ : Finset (κ m)))]
        refine tendsto_finsetProd _ fun r _ ↦ ?_
        by_cases hA : A m r i = 0
        · simpa [hA] using tendsto_const_nhds
        · have h3 := (tendsto_const_nhds (x := ∑ j, A m r j * y j)).div
            (hQ.tendsto_denominator h m r) (hi m r hA)
          rw [div_self (hi m r hA)] at h3
          simpa using h3.rpow_const (p := A m r i) (Or.inl one_ne_zero)
      have h3 : Tendsto (fun n ↦ (∑ i, y i) *
          |∏ r, ((∑ j, A m r j * y j) / d m (Q n) r) ^ A m r i - 1|)
          (atTop ⊓ 𝓟 {n | σ n = m}) (𝓝 0) := by
        simpa using ((h2.sub_const 1).abs).const_mul (∑ i, y i)
      refine squeeze_zero_norm' ?_ h3
      refine eventually_inf_principal.2 (Eventually.of_forall fun n hn ↦ ?_)
      obtain rfl : σ n = m := hn
      obtain ⟨h4, h5⟩ := hQ.nonneg_and_sum_le h n
      rw [hQ.succ, step, ← mul_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h4 i)]
      exact mul_le_mul_of_nonneg_right
        ((single_le_sum (fun j _ ↦ h4 j) (mem_univ i)).trans h5) (abs_nonneg _)
    refine tendsto_iff_forall_eventually_mem.2 fun s hs ↦ ?_
    have h2 : ∀ᶠ n in atTop, ∀ m, σ n = m → Q (n + 1) i - Q n i ∈ s :=
      eventually_all.2 fun m ↦ eventually_inf_principal.1 (h1 m hs)
    filter_upwards [h2] with n hn using hn _ rfl

/-- The totals of the iterates tend to that of the solution. -/
private theorem IsRun.tendsto_sum (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) :
    Tendsto (fun n ↦ ∑ i, Q n i) atTop (𝓝 (∑ i, y i)) := by
  refine tendsto_of_visits (hQ.visits m₀) ?_ ?_
  · simpa [sum_sub_distrib] using tendsto_finsetSum univ fun i _ ↦ hQ.tendsto_succ_sub h i
  · have := tendsto_finsetSum univ fun r _ ↦ hQ.tendsto_denominator h m₀ r
    simpa only [h.denominator_eq, h.sum_rows] using this

/-- The values of the constraints at the iterates tend to those at the solution. -/
private theorem IsRun.tendsto_row (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) (m : Fin k)
    (r : κ m) : Tendsto (fun n ↦ ∑ i, A m r i * Q n i) atTop (𝓝 (∑ i, A m r i * y i)) := by
  refine tendsto_of_visits (hQ.visits m) ?_ ?_
  · simpa [← sum_sub_distrib, ← mul_sub] using
      tendsto_finsetSum univ fun i _ ↦ (hQ.tendsto_succ_sub h i).const_mul (A m r i)
  · have h1 : Tendsto (fun n ↦ d m (Q n) r - ∑ i, A m r i * Q n i) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n ↦ ∑ i, y i - ∑ i, Q n i) (fun n ↦ ?_) (fun n ↦ ?_) ?_
      · obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
        exact sub_nonneg.2 (h.le_denominator m _ h1 h2 r)
      · obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
        have h3 := single_le_sum (f := fun r ↦ d m (Q n) r - ∑ i, A m r i * Q n i)
          (fun r _ ↦ sub_nonneg.2 (h.le_denominator m _ h1 h2 r)) (mem_univ r)
        rw [sum_sub_distrib, h.sum_rows] at h3
        linarith [h.sum_denominator_le m _ h1 h2]
      · simpa using (hQ.tendsto_sum h).const_sub (∑ i, y i)
    simpa using (hQ.tendsto_denominator h m r).sub (h1.mono_left inf_le_left)

/-- The iterates converge to a solution: a cluster point `u` is a solution, and the divergence of
`u` from the iterates decreases to zero. -/
private theorem IsRun.exists_tendsto (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) ∧
      Tendsto Q atTop (𝓝 u) := by
  have hK : ∀ n, Q n ∈ Set.Icc (0 : ι → ℝ) fun _ ↦ ∑ i, y i := by
    intro n
    obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
    exact ⟨h1, fun i ↦ (single_le_sum (fun j _ ↦ h1 j) (mem_univ i)).trans h2⟩
  obtain ⟨u, hu, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hK
  have hrow : ∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i := by
    intro m r
    refine tendsto_nhds_unique ?_ ((hQ.tendsto_row h m r).comp hφ.tendsto_atTop)
    exact tendsto_finsetSum univ fun i _ ↦ (tendsto_pi_nhds.1 hlim i).const_mul _
  refine ⟨u, hu.1, hrow, tendsto_of_divergence hu.1 (fun n ↦ (hK n).1)
    (fun n i hi ↦ hQ.eq_zero h hi hu.1 hrow) (fun n ↦ ?_) ?_⟩
  · rw [← h.sum_rows m₀ u, sum_congr rfl fun r _ ↦ hrow m₀ r, h.sum_rows]
    exact (hQ.nonneg_and_sum_le h n).2
  · exact (tendsto_iff_tendsto_subseq_of_antitone (hQ.antitone_divergence h hu.1 hrow)
      hφ.tendsto_atTop).2 (tendsto_divergence_zero hlim)

/-- When the solution `y` is positive, so is the limit of the iterates: the divergence of `y` from
the iterates is bounded, so their entries are bounded away from zero. -/
private theorem IsRun.limit_pos (h : IsScheme A d y m₀) (hQ : IsRun A d y σ J Q)
    (hy : ∀ i, 0 < y i) {u : ι → ℝ} (hlim : Tendsto Q atTop (𝓝 u)) (i : ι) : 0 < u i := by
  refine (Real.exp_pos (Real.log (y i) - divergence y (Q 0) / y i - 1)).trans_le
    (ge_of_tendsto' (tendsto_pi_nhds.1 hlim i) fun n ↦ ?_)
  obtain ⟨h1, h2⟩ := hQ.nonneg_and_sum_le h n
  have h0 : ∀ j, Q n j = 0 → y j = 0 := fun j hj ↦
    hQ.eq_zero h hj h.solution_nonneg fun _ _ ↦ rfl
  have hpos : 0 < Q n i := (h1 i).lt_of_ne' fun h3 ↦ (hy i).ne' (h0 i h3)
  have h3 := single_le_sum
    (f := fun j ↦ y j * (Real.log (y j) - Real.log (Q n j)) - (y j - Q n j))
    (fun j _ ↦ by
      linarith [sq_sqrt_sub_add_le (hy j).le (h1 j) (h0 j), sq_nonneg (√(y j) - √(Q n j))])
    (mem_univ i)
  rw [sum_sub_distrib, sum_sub_distrib] at h3
  have h4 := hQ.antitone_divergence h h.solution_nonneg (fun _ _ ↦ rfl) (Nat.zero_le n)
  simp only [divergence] at h4
  have h5 : y i * (Real.log (y i) - Real.log (Q n i)) ≤ divergence y (Q 0) + y i := by
    rw [divergence]
    linarith
  rw [← Real.le_log_iff_exp_le hpos]
  have h6 : Real.log (y i) - Real.log (Q n i) ≤ divergence y (Q 0) / y i + 1 := by
    rw [div_add_one (hy i).ne', le_div_iff₀ (hy i)]
    linarith
  linarith

end Run

/-- **Generalized iterative scaling, step by step.** Let `Q` be a sequence of scaling steps for the
sets of constraints `σ 0, σ 1, …`, from a positive start with total at most that of the solution
`y`. Suppose that every set occurs among any `J` consecutive ones. Then `Q` converges to a
nonnegative solution `u` of the constraints. When `y` is positive, so is `u`, and `log (u / Q 0)` is
orthogonal to every `w` that all the constraints annihilate. -/
theorem exists_tendsto_of_step (h : IsScheme A d y m₀) {σ : ℕ → Fin k} {J : ℕ}
    (hσ : ∀ m n, ∃ j < J, σ (n + j) = m) {Q : ℕ → ι → ℝ} (hQ₀ : ∀ i, 0 < Q 0 i)
    (hsum : ∑ i, Q 0 i ≤ ∑ i, y i)
    (hQ : ∀ n, Q (n + 1) = step (A (σ n)) (d (σ n)) y (Q n)) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) ∧
      Tendsto Q atTop (𝓝 u) ∧
      ((∀ i, 0 < y i) → (∀ i, 0 < u i) ∧ ∀ w : ι → ℝ, (∀ m r, ∑ i, A m r i * w i = 0) →
        ∑ i, w i * (Real.log (u i) - Real.log (Q 0 i)) = 0) := by
  have hrun : IsRun A d y σ J Q := ⟨hQ₀, hsum, hQ, hσ⟩
  obtain ⟨u, hu, hrow, hlim⟩ := hrun.exists_tendsto h
  refine ⟨u, hu, hrow, hlim, fun hy ↦ ⟨hrun.limit_pos h hy hlim, fun w hw ↦ ?_⟩⟩
  have h1 := hrun.sum_mul_log h hw fun n i hi ↦
    absurd (hrun.eq_zero h hi h.solution_nonneg fun _ _ ↦ rfl) (hy i).ne'
  have h2 : Tendsto (fun n ↦ ∑ i, w i * Real.log (Q n i)) atTop
      (𝓝 (∑ i, w i * Real.log (u i))) :=
    tendsto_finsetSum univ fun i _ ↦
      ((tendsto_pi_nhds.1 hlim i).log (hrun.limit_pos h hy hlim i).ne').const_mul _
  simp only [h1] at h2
  simp only [mul_sub, sum_sub_distrib]
  exact sub_eq_zero.2 (tendsto_nhds_unique h2 tendsto_const_nhds)

/-! ### Uniqueness of the limit -/

/-- The lower bound for the divergence of `z` from `p n`, in the limit. -/
private theorem sum_sq_add_le_of_tendsto {z u : ι → ℝ} {p : ℕ → ι → ℝ} {a : ℝ}
    (hz : ∀ i, 0 ≤ z i) (hp : ∀ n i, 0 ≤ p n i) (hp₀ : ∀ n i, p n i = 0 → z i = 0)
    (hpu : Tendsto p atTop (𝓝 u)) (h : Tendsto (fun n ↦ divergence z (p n)) atTop (𝓝 a)) :
    ∑ i, (√(z i) - √(u i)) ^ 2 + (∑ i, z i - ∑ i, u i) ≤ a := by
  have h1 := fun i ↦ tendsto_pi_nhds.1 hpu i
  refine le_of_tendsto_of_tendsto' ?_ h fun n ↦ sum_sq_add_le_divergence hz (hp n) (hp₀ n)
  exact (tendsto_finsetSum univ fun i _ ↦ ((h1 i).sqrt.const_sub _).pow 2).add
    ((tendsto_finsetSum univ fun i _ ↦ h1 i).const_sub _)

/-- Uniqueness of the limit for sequences whose entries may be zero where `u` and `v` vanish. The
limits of the divergence of `v` from `p n` and of `u` from `r n` are nonnegative and add up to
zero. -/
private theorem eq_of_tendsto_of_sum_mul_log {u v : ι → ℝ} {p r : ℕ → ι → ℝ}
    (hp : ∀ n i, 0 ≤ p n i) (hr : ∀ n i, 0 ≤ r n i)
    (hp₀ : ∀ n i, p n i = 0 → u i = 0 ∧ v i = 0) (hr₀ : ∀ n i, r n i = 0 → u i = 0 ∧ v i = 0)
    (hpu : Tendsto p atTop (𝓝 u)) (hrv : Tendsto r atTop (𝓝 v)) {c : ℝ}
    (hpc : ∀ n, ∑ i, (u i - v i) * Real.log (p n i) = c)
    (hrc : ∀ n, ∑ i, (u i - v i) * Real.log (r n i) = c) : u = v := by
  have hu : ∀ i, 0 ≤ u i := fun i ↦ ge_of_tendsto' (tendsto_pi_nhds.1 hpu i) fun n ↦ hp n i
  have hv : ∀ i, 0 ≤ v i := fun i ↦ ge_of_tendsto' (tendsto_pi_nhds.1 hrv i) fun n ↦ hr n i
  have h1 : ∀ q : ι → ℝ, ∑ i, (u i - v i) * Real.log (q i) = c → divergence v q =
      divergence u q + (∑ i, v i * Real.log (v i) - ∑ i, u i * Real.log (u i) + c) := by
    intro q hq
    simp only [divergence, mul_sub, sub_mul, sum_sub_distrib] at hq ⊢
    linarith
  have h2 := sum_sq_add_le_of_tendsto (z := v)
    (a := ∑ i, v i * Real.log (v i) - ∑ i, u i * Real.log (u i) + c) hv hp
    (fun n i hi ↦ (hp₀ n i hi).2) hpu (by
      simpa only [h1 _ (hpc _), zero_add] using (tendsto_divergence_zero hpu).add_const _)
  have h3 := sum_sq_add_le_of_tendsto (z := u)
    (a := -(∑ i, v i * Real.log (v i) - ∑ i, u i * Real.log (u i) + c)) hu hr
    (fun n i hi ↦ (hr₀ n i hi).1) hrv (by
      have h4 : ∀ n, divergence u (r n) = divergence v (r n) +
          -(∑ i, v i * Real.log (v i) - ∑ i, u i * Real.log (u i) + c) := fun n ↦ by
        rw [h1 _ (hrc n)]
        ring
      simpa only [h4, zero_add] using (tendsto_divergence_zero hrv).add_const _)
  have h4 : ∑ i, (√(u i) - √(v i)) ^ 2 = 0 := by
    have h5 : 0 ≤ ∑ i, (√(v i) - √(u i)) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    have h6 : 0 ≤ ∑ i, (√(u i) - √(v i)) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  funext i
  have h5 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 h4 i (mem_univ i)
  exact (Real.sqrt_inj (hu i) (hv i)).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))

/-! ### Cycles -/

/-- Every residue `m` modulo `k` occurs among `k` consecutive numbers. -/
theorem exists_ofNat_add_eq [NeZero k] (m : Fin k) (n : ℕ) : ∃ j < k, Fin.ofNat k (n + j) = m := by
  have hk : 0 < k := Nat.pos_of_neZero k
  refine ⟨(m + (k - n % k)) % k, Nat.mod_lt _ hk, Fin.ext ?_⟩
  have h1 : n % k < k := Nat.mod_lt _ hk
  rw [Fin.val_ofNat, Nat.add_mod_mod, ← Nat.mod_add_mod,
    show n % k + (m + (k - n % k)) = m + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]

/-- The sequence of the steps of the cycles from `q₀`. -/
private noncomputable def steps [NeZero k] (A : (m : Fin k) → κ m → ι → ℝ)
    (d : (m : Fin k) → (ι → ℝ) → κ m → ℝ) (y q₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => q₀
  | n + 1 => step (A (Fin.ofNat k n)) (d (Fin.ofNat k n)) y (steps A d y q₀ n)

private theorem steps_mul_add [NeZero k] (q₀ : ι → ℝ) (n j : ℕ) (hj : j ≤ k) :
    steps A d y q₀ (k * n + j) = ((List.finRange k).take j).foldl
      (fun q m ↦ step (A m) (d m) y q) (steps A d y q₀ (k * n)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Fin.ofNat k (k * n + j) = ⟨j, hj⟩ := by
      ext
      simp [Nat.mod_eq_of_lt hj]
    rw [← add_assoc, steps, ih (Nat.le_of_succ_le hj), h1, List.take_add_one,
      List.getElem?_eq_getElem (by simpa using hj)]
    simp

private theorem steps_mul [NeZero k] (q₀ : ι → ℝ) (n : ℕ) :
    steps A d y q₀ (k * n) = (cycle A d y)^[n] q₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.mul_succ, steps_mul_add _ _ _ le_rfl, cycle,
      List.take_of_length_le (by simp)]

/-! ### Convergence for a nonnegative solution -/

/-- The iterates of whole cycles of generalized iterative scaling, from a positive start `q₀` with a
total of at most that of `y`, converge. The limit `u` satisfies the constraints, and it is the limit
of positive members `p n` of the log-linear family of `q₀`: the vector `log (p n / q₀)` is
orthogonal to every `w` that all the constraints annihilate. When `q₀` satisfies the constraints of
the set `m₀`, so do the `p n`. -/
theorem exists_tendsto (h : IsScheme A d y m₀) {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 < q₀ i)
    (hsum : ∑ i, q₀ i ≤ ∑ i, y i) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) ∧
      Tendsto (fun n ↦ (cycle A d y)^[n] q₀) atTop (𝓝 u) ∧
      ∃ p : ℕ → ι → ℝ, (∀ n i, 0 < p n i) ∧ Tendsto p atTop (𝓝 u) ∧
        (∀ n (w : ι → ℝ), (∀ m r, ∑ i, A m r i * w i = 0) →
          ∑ i, w i * (Real.log (p n i) - Real.log (q₀ i)) = 0) ∧
        ((∀ r, ∑ i, A m₀ r i * q₀ i = ∑ i, A m₀ r i * y i) →
          ∀ n r, ∑ i, A m₀ r i * p n i = ∑ i, A m₀ r i * y i) := by
  have : NeZero k := ⟨(Nat.zero_le m₀).trans_lt m₀.2 |>.ne'⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨q₀, fun i ↦ (hq₀ i).le, by simp, tendsto_pi_nhds.2 isEmptyElim, fun _ ↦ q₀,
      fun _ ↦ hq₀, tendsto_const_nhds, by simp, by simp⟩
  -- The limit of the iterates.
  have hrun : IsRun A d y (Fin.ofNat k) k (steps A d y q₀) :=
    ⟨hq₀, hsum, fun _ ↦ rfl, exists_ofNat_add_eq⟩
  obtain ⟨u, hu, hrow, hlim⟩ := hrun.exists_tendsto h
  -- Positive vectors `z n` that tend to `y`.
  have hs : 0 < ∑ i, q₀ i := sum_pos (fun i _ ↦ hq₀ i) univ_nonempty
  have hN : 0 < ∑ i, y i := hs.trans_le hsum
  set c : ℝ := (∑ i, y i) / ∑ i, q₀ i with hc
  have hc₀ : 0 < c := div_pos hN hs
  set z : ℕ → ι → ℝ := fun n i ↦
    (1 - 1 / ((n : ℝ) + 1)) * y i + 1 / ((n : ℝ) + 1) * (c * q₀ i) with hz
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    ⟨Nat.one_div_pos_of_nat, by simpa using Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le n)⟩
  have hzpos : ∀ n i, 0 < z n i := fun n i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hε n).2) (h.solution_nonneg i))
      (mul_pos (hε n).1 (mul_pos hc₀ (hq₀ i)))
  have hzrow : ∀ n m r, ∑ i, A m r i * z n i = (1 - 1 / ((n : ℝ) + 1)) * ∑ i, A m r i * y i +
      1 / ((n : ℝ) + 1) * (c * ∑ i, A m r i * q₀ i) := by
    intro n m r
    simp only [hz, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hzsum : ∀ n, ∑ i, z n i = ∑ i, y i := by
    intro n
    simp only [hz, sum_add_distrib, ← mul_sum]
    rw [hc, div_mul_cancel₀ _ hs.ne']
    ring
  have hzlim : ∀ m r, Tendsto (fun n ↦ ∑ i, A m r i * z n i) atTop
      (𝓝 (∑ i, A m r i * y i)) := by
    intro m r
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [hzrow, sub_zero, one_mul, zero_mul, add_zero] using
      ((h1.const_sub 1).mul_const (∑ i, A m r i * y i)).add
        (h1.mul_const (c * ∑ i, A m r i * q₀ i))
  have hscheme : ∀ n, IsScheme A d (z n) m₀ := fun n ↦
    { nonneg := h.nonneg
      sum_eq_one := h.sum_eq_one
      solution_nonneg := fun i ↦ (hzpos n i).le
      le_denominator := by simpa only [hzsum] using h.le_denominator
      sum_denominator_le := by simpa only [hzsum] using h.sum_denominator_le
      denominator_eq := h.denominator_eq }
  -- The members of the family with the values of the constraints at `z n`.
  have hP : ∀ n, ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      (∀ m r, ∑ i, A m r i * v i = ∑ i, A m r i * z n i) ∧
      ∀ w : ι → ℝ, (∀ m r, ∑ i, A m r i * w i = 0) →
        ∑ i, w i * (Real.log (v i) - Real.log (q₀ i)) = 0 := by
    intro n
    obtain ⟨v, -, h1, -, h2⟩ := exists_tendsto_of_step (hscheme n) exists_ofNat_add_eq
      (Q := steps A d (z n) q₀) hq₀ (by rw [hzsum]; exact hsum) fun _ ↦ rfl
    exact ⟨v, (h2 (hzpos n)).1, h1, (h2 (hzpos n)).2⟩
  choose P hPpos hProw hPlog using hP
  have hPsum : ∀ n, ∑ i, P n i = ∑ i, y i := fun n ↦ by
    rw [← h.sum_rows m₀, sum_congr rfl fun r _ ↦ hProw n m₀ r, h.sum_rows, hzsum]
  obtain ⟨v, hv, φ, hφ, hPlim⟩ := (isCompact_Icc (a := (0 : ι → ℝ))
    (b := fun _ ↦ ∑ i, y i)).tendsto_subseq (x := P) fun n ↦ ⟨fun i ↦ (hPpos n i).le, fun i ↦
      (single_le_sum (fun j _ ↦ (hPpos n j).le) (mem_univ i)).trans (hPsum n).le⟩
  have hvrow : ∀ m r, ∑ i, A m r i * v i = ∑ i, A m r i * y i := by
    intro m r
    refine tendsto_nhds_unique (tendsto_finsetSum univ fun i _ ↦
      (tendsto_pi_nhds.1 hPlim i).const_mul (A m r i)) ?_
    simpa only [Function.comp_def, hProw] using (hzlim m r).comp hφ.tendsto_atTop
  -- The members of the family tend to the limit of the iterates.
  have huv : ∀ m r, ∑ i, A m r i * (u i - v i) = 0 := fun m r ↦ by
    simp only [mul_sub, sum_sub_distrib, hrow, hvrow, sub_self]
  have h0 : ∀ n i, steps A d y q₀ n i = 0 → u i = 0 ∧ v i = 0 := fun n i hi ↦
    ⟨hrun.eq_zero h hi hu hrow, hrun.eq_zero h hi hv.1 hvrow⟩
  obtain rfl : u = v := by
    refine eq_of_tendsto_of_sum_mul_log (p := steps A d y q₀) (r := P ∘ φ)
      (c := ∑ i, (u i - v i) * Real.log (q₀ i))
      (fun n ↦ (hrun.nonneg_and_sum_le h n).1) (fun n i ↦ (hPpos _ i).le) h0
      (fun n i hi ↦ absurd hi (hPpos _ i).ne') hlim hPlim
      (hrun.sum_mul_log h huv fun n i hi ↦ by simp [h0 n i hi]) fun n ↦ ?_
    have h1 := hPlog (φ n) _ huv
    simp only [mul_sub, sum_sub_distrib] at h1
    exact sub_eq_zero.1 h1
  refine ⟨u, hu, hrow, ?_, P ∘ φ, fun n ↦ hPpos _, hPlim, fun n ↦ hPlog _, fun h1 n r ↦ ?_⟩
  · simpa only [Function.comp_def, steps_mul, id] using
      hlim.comp (tendsto_id.const_mul_atTop' (Nat.pos_of_neZero k))
  · have h2 : c = 1 := by
      rw [hc, ← h.sum_rows m₀ q₀]
      simp only [h1, h.sum_rows]
      exact div_self hN.ne'
    rw [Function.comp_apply, hProw, hzrow, h1, h2]
    ring

/-- The limit is unique: two limits `u` and `v` of positive members of the log-linear family of `q₀`
that satisfy the same constraints are equal. The hypothesis on the constraints is that `u - v` is
orthogonal to `log (p n / q₀)` and to `log (r n / q₀)`. -/
theorem eq_of_tendsto {u v q₀ : ι → ℝ} {p r : ℕ → ι → ℝ} (hp : ∀ n i, 0 < p n i)
    (hr : ∀ n i, 0 < r n i) (hpu : Tendsto p atTop (𝓝 u)) (hrv : Tendsto r atTop (𝓝 v))
    (hp' : ∀ n, ∑ i, (u i - v i) * (Real.log (p n i) - Real.log (q₀ i)) = 0)
    (hr' : ∀ n, ∑ i, (u i - v i) * (Real.log (r n i) - Real.log (q₀ i)) = 0) : u = v := by
  simp only [mul_sub, sum_sub_distrib] at hp' hr'
  exact eq_of_tendsto_of_sum_mul_log (fun n i ↦ (hp n i).le) (fun n i ↦ (hr n i).le)
    (fun n i hi ↦ absurd hi (hp n i).ne') (fun n i hi ↦ absurd hi (hr n i).ne') hpu hrv
    (fun n ↦ sub_eq_zero.1 (hp' n)) fun n ↦ sub_eq_zero.1 (hr' n)

end GeneralizedIterativeScaling
