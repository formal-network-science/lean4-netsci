module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi

/-! # Random subsets with independent elements

Facts about `setBer(Set.univ, p)`, the law of a random subset of `E` that contains each element with
probability `p`, independently, for a type `E` of any cardinality.

* `hasLaw_inter_setBernoulli`, `iIndepFun_inter_setBernoulli`: the trace of the random set on `S`
  has the law `setBer(S, p)`, and its traces on pairwise disjoint sets are independent.
* `DeterminedBy A S`: whether `ω ∈ A` depends only on `ω ∩ S`; events determined by disjoint sets
  are independent (`iIndepSet_of_determinedBy`).
* `setBernoulli_mono`: the probability of an increasing event is a monotone function of `p`.
* `pow_mul_le_of_isUpperSet`: requiring the presence of finitely many elements costs an increasing
  event at most the factor `p ^ k`.
* `map_preimage_setBernoulli`: the preimage of the random set under an injection has the same law.

These are the first facts of percolation (Broadbent and Hammersley 1957), where `E` is the set of
the bonds, and of sampling with independent choices (Goodman 1961), where it is a population. -/

@[expose] public section

open MeasureTheory unitInterval

namespace ProbabilityTheory

variable {E F ι : Type*} {p p' : I} {A B : Set (Set E)} {S T : Set E}

/-! ### Finite sets of elements -/

/-- The sets that contain a finite set form a measurable set. -/
theorem measurableSet_superset (s : Finset E) : MeasurableSet {ω : Set E | (s : Set E) ⊆ ω} := by
  have h : {ω : Set E | (s : Set E) ⊆ ω} = ⋂ e ∈ s, {ω : Set E | e ∈ ω} := by
    ext ω
    simp [Set.subset_def]
  rw [h]
  exact Finset.measurableSet_biInter s fun e _ => measurableSet_mem e

/-- Under `setBer(Set.univ, p)` the indicators of the elements have the law of independent Bernoulli
variables. -/
private theorem map_mem_setBernoulli (p : I) :
    (setBer(Set.univ, p) : Measure (Set E)).map (fun ω e => e ∈ ω) =
      Measure.infinitePi fun _ : E => Ber(True, False, p) := by
  have h : (setBer(Set.univ, p) : Measure (Set E)) =
      (Measure.infinitePi fun _ : E => Ber(True, False, p)).map fun q : E → Prop => {e | q e} := by
    rw [setBernoulli_eq_map]
    simp only [Set.mem_univ]
  have hm : Measurable fun (ω : Set E) (e : E) => e ∈ ω :=
    measurable_pi_iff.2 fun e => measurable_set_mem e
  rw [h, Measure.map_map hm measurable_setOfPred]
  exact Measure.map_id

/-- The probability that `e ∈ ω` holds with the prescribed truth values on a finite set of elements.
-/
private theorem setBernoulli_box (p : I) (s : Finset E) (t : Set Prop) :
    setBer(Set.univ, p).real {ω : Set E | ∀ e ∈ s, (e ∈ ω) ∈ t} =
      Ber(True, False, p).real t ^ s.card := by
  have hm : Measurable fun (ω : Set E) (e : E) => e ∈ ω :=
    measurable_pi_iff.2 fun e => measurable_set_mem e
  have h : {ω : Set E | ∀ e ∈ s, (e ∈ ω) ∈ t} =
      (fun (ω : Set E) (e : E) => e ∈ ω) ⁻¹' (Set.pi (s : Set E) fun _ => t) := by
    ext ω
    simp [Set.mem_pi]
  rw [measureReal_def, h, ← Measure.map_apply hm (.pi s.countable_toSet fun _ _ => .of_discrete),
    map_mem_setBernoulli, Measure.infinitePi_pi _ fun _ _ => .of_discrete, ENNReal.toReal_prod]
  simp [measureReal_def]

/-- The probability that finitely many given elements are all present. -/
theorem setBernoulli_real_superset (p : I) (s : Finset E) :
    setBer(Set.univ, p).real {ω : Set E | (s : Set E) ⊆ ω} = (p : ℝ) ^ s.card := by
  have h := setBernoulli_box p s {q | q}
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem p .of_discrete (by simp) (by simp)] at h
  rw [← h]
  rfl

/-- The probability that finitely many given elements are all absent. -/
theorem setBernoulli_real_disjoint (p : I) (s : Finset E) :
    setBer(Set.univ, p).real {ω : Set E | Disjoint (s : Set E) ω} = (1 - p : ℝ) ^ s.card := by
  have h := setBernoulli_box p s {q | ¬ q}
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem p .of_discrete (by simp) (by simp)] at h
  rw [← h]
  congr 1
  ext ω
  simp [Set.disjoint_left]

/-- Each element is present with probability `p`. -/
theorem setBernoulli_real_mem (e : E) (p : I) :
    setBer(Set.univ, p).real {ω : Set E | e ∈ ω} = p := by
  simpa using setBernoulli_real_superset p {e}

/-! ### Traces -/

/-- Changing the state of each element separately turns a random set with independent elements into
a random set with independent elements. -/
theorem map_setOf_setBernoulli (p : I) (f : E → Prop → Prop) :
    (setBer(Set.univ, p) : Measure (Set E)).map (fun ω => {e | f e (e ∈ ω)}) =
      (Measure.infinitePi fun e : E => Ber(f e True, f e False, p)).map (fun q => {e | q e}) := by
  have h := Measure.infinitePi_map_pi (fun e : E => Ber(e ∈ (Set.univ : Set E), False, p))
    (f := f) (fun _ => Measurable.of_discrete)
  have h' : (fun e : E => Ber(e ∈ (Set.univ : Set E), False, p).map (f e)) =
      fun e => Ber(f e True, f e False, p) := by
    funext e
    rw [map_bernoulliMeasure' _ _ Measurable.of_discrete]
    simp
  rw [h'] at h
  rw [← h, setBernoulli_eq_map, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The trace on `S` of the random set has the law `setBer(S, p)`. -/
theorem hasLaw_inter_setBernoulli (S : Set E) (p : I) :
    HasLaw (fun ω : Set E => ω ∩ S) setBer(S, p) setBer(Set.univ, p) where
  aemeasurable := by fun_prop
  map_eq := by
    refine (map_setOf_setBernoulli p fun e q => q ∧ e ∈ S).trans ?_
    rw [setBernoulli_eq_map]
    simp

/-- The indicators of the elements of a family without repetitions have the law of independent
Bernoulli variables. -/
private theorem map_mem_comp_setBernoulli {f : F → E} (hf : Function.Injective f) (p : I) :
    (setBer(Set.univ, p) : Measure (Set E)).map (fun ω a => f a ∈ ω) =
      Measure.infinitePi fun _ : F => Ber(True, False, p) := by
  have hm : Measurable fun (ω : Set E) (e : E) => e ∈ ω :=
    measurable_pi_iff.2 fun e => measurable_set_mem e
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : E => Ber(True, False, p)) hf,
    ← map_mem_setBernoulli, Measure.map_map (by fun_prop) hm]
  rfl

/-- The families of indicators of the elements of pairwise disjoint sets are independent. -/
private theorem iIndepFun_mem {S : ι → Set E} (hS : Pairwise (Function.onFun Disjoint S)) (p : I) :
    iIndepFun (fun (i : ι) (ω : Set E) (e : S i) => (e : E) ∈ ω) setBer(Set.univ, p) := by
  have hm : ∀ i, Measurable fun (ω : Set E) (e : S i) => (e : E) ∈ ω := fun i =>
    measurable_pi_iff.2 fun e => measurable_set_mem (e : E)
  have hinj : Function.Injective fun x : (i : ι) × S i => (x.2 : E) := by
    rintro ⟨i, e, he⟩ ⟨j, e', he'⟩ h
    obtain rfl : e = e' := h
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hS hij) he he'
    rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  simp_rw [fun i => map_mem_comp_setBernoulli (Subtype.val_injective (p := (· ∈ S i))) p]
  rw [← Measure.infinitePi_map_piCurry (X := fun (i : ι) (_ : S i) => Prop)
      (fun (i : ι) (_ : S i) => Ber(True, False, p)),
    ← map_mem_comp_setBernoulli hinj p]
  exact (Measure.map_map (MeasurableEquiv.piCurry fun (i : ι) (_ : S i) => Prop).measurable
    (measurable_pi_iff.2 fun x : (i : ι) × S i => measurable_set_mem (x.2 : E))).symm

/-- The traces of the random set on pairwise disjoint sets are independent. -/
theorem iIndepFun_inter_setBernoulli {S : ι → Set E} (hS : Pairwise (Function.onFun Disjoint S))
    (p : I) : iIndepFun (fun i (ω : Set E) => ω ∩ S i) setBer(Set.univ, p) := by
  have hm (i : ι) : Measurable fun q : S i → Prop => {e | ∃ h : e ∈ S i, q ⟨e, h⟩} := by
    refine measurable_set_iff.2 fun e => ?_
    by_cases h : e ∈ S i
    · simpa [h] using measurable_pi_apply (⟨e, h⟩ : S i)
    · simp [h]
  refine ((iIndepFun_mem hS p).comp _ hm).congr fun i => .of_forall fun ω => ?_
  ext e
  simp [and_comm]

/-! ### Events determined by a set of elements -/

/-- The event `A` on subsets `ω` of `E` depends only on `ω ∩ S`. -/
def DeterminedBy (A : Set (Set E)) (S : Set E) : Prop :=
  ∀ ω ω' : Set E, ω ∩ S = ω' ∩ S → ω ∈ A → ω' ∈ A

/-- An event that depends only on `ω ∩ S` depends only on `ω ∩ T` for every `T ⊇ S`. -/
theorem DeterminedBy.mono (h : DeterminedBy A S) (hST : S ⊆ T) : DeterminedBy A T := by
  intro ω ω' hω
  apply h
  rw [← Set.inter_eq_self_of_subset_right hST, ← Set.inter_assoc, hω, Set.inter_assoc]

/-- The complement of an event that depends only on `ω ∩ S`. -/
theorem DeterminedBy.compl (h : DeterminedBy A S) : DeterminedBy Aᶜ S :=
  fun ω ω' hω hA hA' => hA (h ω' ω hω.symm hA')

/-- Events determined by pairwise disjoint sets of elements are independent. -/
theorem iIndepSet_of_determinedBy {A : ι → Set (Set E)} {S : ι → Set E}
    (hA : ∀ i, DeterminedBy (A i) (S i)) (hS : Pairwise (Function.onFun Disjoint S))
    (mA : ∀ i, MeasurableSet (A i)) (p : I) : iIndepSet A setBer(Set.univ, p) := by
  rw [iIndepSet_iff_meas_biInter mA]
  intro s
  refine (iIndepFun_inter_setBernoulli hS p).meas_biInter fun i _ => ⟨A i, mA i, ?_⟩
  ext ω
  have h : ω ∩ S i ∩ S i = ω ∩ S i := by rw [Set.inter_assoc, Set.inter_self]
  exact ⟨hA i _ _ h, hA i _ _ h.symm⟩

/-- Two events determined by disjoint sets of elements are independent. -/
theorem DeterminedBy.measureReal_inter (hA : DeterminedBy A S) (hB : DeterminedBy B T)
    (hST : Disjoint S T) (mA : MeasurableSet A) (mB : MeasurableSet B) (p : I) :
    setBer(Set.univ, p).real (A ∩ B) =
      setBer(Set.univ, p).real A * setBer(Set.univ, p).real B := by
  have hS : Pairwise (Function.onFun Disjoint fun b : Bool => bif b then S else T) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hST.symm
    · exact hST
    · exact absurd rfl h
  have h := (iIndepSet_of_determinedBy (A := fun b : Bool => bif b then A else B)
    (by rintro (_ | _); exacts [hB, hA]) hS (by rintro (_ | _); exacts [mB, mA]) p).meas_biInter
    Finset.univ
  simp only [Finset.mem_univ, Set.iInter_true, Fintype.prod_bool, Bool.cond_true,
    Bool.cond_false] at h
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← h]
  congr 2
  ext ω
  simp [and_comm]

/-- `DeterminedBy.measureReal_inter`, for the measure with values in `ℝ≥0∞`. -/
theorem DeterminedBy.measure_inter (hA : DeterminedBy A S) (hB : DeterminedBy B T)
    (hST : Disjoint S T) (mA : MeasurableSet A) (mB : MeasurableSet B) (p : I) :
    setBer(Set.univ, p) (A ∩ B) = setBer(Set.univ, p) A * setBer(Set.univ, p) B := by
  have h := hA.measureReal_inter hB hST mA mB p
  simp only [measureReal_def, ← ENNReal.toReal_mul] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h

/-! ### Increasing events -/

/-- The set of the elements whose uniform variable on the unit interval is at most `p` has the law
`setBer(Set.univ, p)`. -/
private theorem setBernoulli_eq_map_uniform (p : I) :
    (setBer(Set.univ, p) : Measure (Set E)) =
      (Measure.infinitePi fun _ : E => (volume : Measure I)).map (fun U => {e | U e ≤ p}) := by
  have hlaw : (volume : Measure I).map (fun u => u ≤ p) = Ber(True, False, p) := by
    have hm : Measurable fun u : I => u ≤ p := measurableSet_setOfPred.1 measurableSet_Iic
    refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro t ht h1 h0 <;> rw [Measure.map_apply hm ht]
    · have : (fun u : I => u ≤ p) ⁻¹' t = Set.univ := by
        ext u
        by_cases hu : u ≤ p <;> simp [hu, h1, h0]
      rw [this, measure_univ]
    · have : (fun u : I => u ≤ p) ⁻¹' t = Set.Iic p := by
        ext u
        by_cases hu : u ≤ p <;> simp [hu, h1, h0]
      rw [this, unitInterval.volume_Iic, ENNReal.ofReal]
      congr 1
      exact Real.toNNReal_of_nonneg p.2.1
    · have : (fun u : I => u ≤ p) ⁻¹' t = Set.Ioi p := by
        ext u
        by_cases hu : u ≤ p <;> simp [hu, h1, h0, ← not_le]
      rw [this, unitInterval.volume_Ioi, ENNReal.ofReal]
      congr 1
      exact Real.toNNReal_of_nonneg (σ p).2.1
    · have : (fun u : I => u ≤ p) ⁻¹' t = ∅ := by
        ext u
        by_cases hu : u ≤ p <;> simp [hu, h1, h0]
      rw [this, measure_empty]
  have hm : Measurable fun (U : E → I) (e : E) => U e ≤ p :=
    measurable_pi_iff.2 fun e => measurableSet_setOfPred.1
      (measurableSet_le (measurable_pi_apply e) measurable_const)
  rw [setBernoulli_eq_map]
  simp only [Set.mem_univ]
  rw [← hlaw, ← Measure.infinitePi_map_pi _ fun _ => measurableSet_setOfPred.1 measurableSet_Iic,
    Measure.map_map measurable_setOfPred hm]
  rfl

/-- The probability of an increasing event is a monotone function of `p`. -/
theorem setBernoulli_mono (hA : IsUpperSet A) (mA : MeasurableSet A) (h : p ≤ p') :
    setBer(Set.univ, p) A ≤ setBer(Set.univ, p') A := by
  have hm : ∀ q : I, Measurable fun U : E → I => {e | U e ≤ q} := fun q =>
    measurable_set_iff.2 fun e => measurableSet_setOfPred.1
      (measurableSet_le (measurable_pi_apply e) measurable_const)
  rw [setBernoulli_eq_map_uniform p, setBernoulli_eq_map_uniform p', Measure.map_apply (hm p) mA,
    Measure.map_apply (hm p') mA]
  exact measure_mono fun U hU => hA (fun e he => le_trans he h) hU

/-- For an increasing event `A`, the probability that `A` occurs and the elements of `s` are all
present is at least `p ^ s.card` times the probability of `A`: adding the elements of `s` keeps `A`,
and the event that `ω ∪ s ∈ A` does not depend on them. -/
theorem pow_mul_le_of_isUpperSet (hA : IsUpperSet A) (mA : MeasurableSet A) (s : Finset E) (p : I) :
    (p : ℝ) ^ s.card * setBer(Set.univ, p).real A ≤
      setBer(Set.univ, p).real ({ω : Set E | (s : Set E) ⊆ ω} ∩ A) := by
  let B : Set (Set E) := {ω | ω ∪ s ∈ A}
  have mB : MeasurableSet B :=
    (measurable_id.union measurable_const : Measurable fun ω => ω ∪ (s : Set E)) mA
  have hB : DeterminedBy B (s : Set E)ᶜ := by
    intro ω ω' h hω
    have : ω ∪ s = ω' ∪ s := by
      rw [← Set.sdiff_union_self, Set.sdiff_eq, h, ← Set.sdiff_eq, Set.sdiff_union_self]
    change ω' ∪ s ∈ A
    rw [← this]
    exact hω
  have hs : DeterminedBy {ω : Set E | (s : Set E) ⊆ ω} (s : Set E) := by
    intro ω ω' h hω e he
    exact (h ▸ ⟨hω he, he⟩ : e ∈ ω' ∩ s).1
  have hAB : {ω : Set E | (s : Set E) ⊆ ω} ∩ A = {ω : Set E | (s : Set E) ⊆ ω} ∩ B := by
    ext ω
    refine and_congr_right fun h => ?_
    change ω ∈ A ↔ ω ∪ s ∈ A
    rw [Set.union_eq_self_of_subset_right h]
  rw [hAB, hs.measureReal_inter hB disjoint_compl_right (measurableSet_superset s) mB,
    setBernoulli_real_superset]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => hA Set.subset_union_left hω)
    (pow_nonneg p.2.1 _)

/-! ### Preimages -/

/-- The preimage under a map is a measurable function of the set. -/
theorem measurable_preimage (f : E → F) : Measurable fun ω : Set F => f ⁻¹' ω :=
  measurable_set_iff.2 fun e => measurable_set_mem (f e)

/-- The preimage under an injection of a random set with independent elements has the same law. -/
theorem map_preimage_setBernoulli {f : E → F} (hf : Function.Injective f) (p : I) :
    (setBer(Set.univ, p) : Measure (Set F)).map (fun ω => f ⁻¹' ω) = setBer(Set.univ, p) := by
  have hm : Measurable fun (ω : Set F) (a : E) => f a ∈ ω :=
    measurable_pi_iff.2 fun a => measurable_set_mem (f a)
  have h := map_mem_comp_setBernoulli hf p
  rw [setBernoulli_eq_map (Set.univ : Set E)]
  simp only [Set.mem_univ]
  rw [← h, Measure.map_map measurable_setOfPred hm]
  rfl

/-- The probability of an event on the preimage of the random set under an injection. -/
theorem setBernoulli_real_preimage {f : E → F} (hf : Function.Injective f) (p : I) {A : Set (Set E)}
    (mA : MeasurableSet A) :
    setBer(Set.univ, p).real {ω : Set F | f ⁻¹' ω ∈ A} = setBer(Set.univ, p).real A := by
  rw [measureReal_def, measureReal_def, ← map_preimage_setBernoulli hf p,
    Measure.map_apply (measurable_preimage _) mA]
  rfl

end ProbabilityTheory
