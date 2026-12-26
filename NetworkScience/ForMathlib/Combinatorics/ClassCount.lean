module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.NatCard
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Subsets, multisets and maps with prescribed counts in each class

A map `f : α → γ` sorts the elements of a finite set `U` into classes `U_x = {a ∈ U | f a = x}`.

* `Finset.card_powerset_filter_card_fiber_eq`: the subsets of `U` with exactly `k x` elements in
  each class `U_x` number `∏_x C(|U_x|, k x)`.
* `Finset.natCard_multiset_filter_card_fiber_eq`: the multisets of elements of `U` with `k x`
  elements (with multiplicity) in each class number `∏_x multichoose(|U_x|, k x)`.
* `Fintype.natCard_card_fiber_eq_multinomial`: the maps `f : α → β` whose fibre over each `b` has
  `k b` elements number `|α|! / ∏_b (k b)!`, when `∑_b k b = |α|`. The permutations of `α` act on
  them transitively (`Equiv.Perm.exists_comp_eq`), and `∏_b (k b)!` permutations preserve a given
  one (`Fintype.card_filter_comp_eq`). `Fintype.card_filter_card_fiber_eq_multinomial` states it
  for a `Finset` of maps, and `Fintype.card_filter_card_fiber_mul_prod_factorial` multiplied out.
* `Fintype.natCard_card_fiber_fiber_eq_prod_multinomial`: the maps `g : α → β` that send `M x y`
  elements of each class `x` of a map `c : α → γ` to each `y` number `∏_x d_x! / ∏_y (M x y)!`,
  `d_x` the size of the class `x`. -/

@[expose] public section

open Finset

namespace Finset

variable {α γ : Type*} [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- The subsets of `U` with exactly `k x` elements in each class `{a ∈ U | f a = x}` number
`∏_x C(|{a ∈ U | f a = x}|, k x)`. -/
theorem card_powerset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    #{F ∈ U.powerset | ∀ x, #{a ∈ F | f a = x} = k x} =
      ∏ x, (#{a ∈ U | f a = x}).choose (k x) := by
  -- the pieces F ∩ U_x, one in each class
  set T := Fintype.piFinset (fun x => ({a ∈ U | f a = x} : Finset α).powersetCard (k x)) with hT
  have hcard : #T = ∏ x, (#{a ∈ U | f a = x}).choose (k x) := by
    rw [hT, Fintype.card_piFinset]
    exact prod_congr rfl fun x _ => card_powersetCard _ _
  rw [← hcard]
  refine card_nbij' (fun F x => {a ∈ F | f a = x}) (fun G => univ.biUnion G) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_coe, mem_filter, mem_powerset] at hF
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard]
    intro x
    refine ⟨fun a ha => ?_, hF.2 x⟩
    simp only [mem_filter] at ha ⊢
    exact ⟨hF.1 ha.1, ha.2⟩
  · intro G hG
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard] at hG
    simp only [mem_coe, mem_filter, mem_powerset]
    have hsub : ∀ x, ∀ a ∈ G x, a ∈ U ∧ f a = x := fun x a ha => by
      have := (hG x).1 ha; simpa using this
    refine ⟨fun a ha => ?_, fun x => ?_⟩
    · obtain ⟨y, -, hy⟩ := mem_biUnion.mp ha
      exact (hsub y a hy).1
    · rw [← (hG x).2]
      congr 1
      ext a
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩
        rwa [(hsub y a hy).2]
      · intro ha
        exact ⟨⟨x, ha⟩, (hsub x a ha).2⟩
  · intro F hF
    simp only [mem_coe, mem_filter, mem_powerset] at hF
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨f a, h, rfl⟩⟩
  · intro G hG
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard] at hG
    have hsub : ∀ x, ∀ a ∈ G x, a ∈ U ∧ f a = x := fun x a ha => by
      have := (hG x).1 ha; simpa using this
    funext x
    ext a
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rwa [(hsub y a hy).2]
    · intro ha
      exact ⟨⟨x, ha⟩, (hsub x a ha).2⟩

/-- A multiset is the sum of its parts in the classes `{a | f a = x}`. -/
private theorem sum_filter_fiber (f : α → γ) (m : Multiset α) :
    ∑ x, m.filter (f · = x) = m := by
  ext a
  rw [Multiset.count_sum']
  simp only [Multiset.count_filter]
  rw [Finset.sum_ite_eq univ (f a) (fun _ => m.count a)]
  simp

/-- Multisets `G x` with their elements in the classes `{a ∈ U | f a = x}`: the part of their sum
in the class of `y` is `G y`. -/
private theorem filter_sum_fiber (U : Finset α) (f : α → γ)
    (G : ∀ x, Multiset {a // a ∈ ({a ∈ U | f a = x} : Finset α)}) (y : γ) :
    (∑ x, (G x).map Subtype.val).filter (f · = y) = (G y).map Subtype.val := by
  have hmem : ∀ x, ∀ a ∈ (G x).map Subtype.val, f a = x := by
    intro x a ha
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_filter.mp b.2).2
  ext a
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single y]
    · intro x _ hxy
      exact Multiset.count_eq_zero.mpr fun ha => hxy (h ▸ (hmem x a ha).symm)
    · simp
  · exact (Multiset.count_eq_zero.mpr fun ha => h (hmem y a ha)).symm

/-- The multisets of elements of `U` with exactly `k x` elements, counted with multiplicity, in
each class `{a ∈ U | f a = x}` number `∏_x multichoose(|{a ∈ U | f a = x}|, k x)`. -/
theorem natCard_multiset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    Nat.card {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} =
      ∏ x, Nat.multichoose (#{a ∈ U | f a = x}) (k x) := by
  -- a multiset splits into its parts in the classes, one multiset of size `k x` in each class
  let e : {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} ≃
      ∀ x, Sym {a // a ∈ ({a ∈ U | f a = x} : Finset α)} (k x) :=
    { toFun := fun m x =>
        ⟨(m.1.filter (f · = x)).pmap Subtype.mk fun a ha =>
            mem_filter.mpr ⟨m.2.1 a (Multiset.mem_of_mem_filter ha),
              (Multiset.mem_filter.mp ha).2⟩,
          by rw [Multiset.card_pmap]; exact m.2.2 x⟩
      invFun := fun G => by
        refine ⟨∑ x, (G x).toMultiset.map Subtype.val, fun a ha => ?_, fun y => ?_⟩
        · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp ha
          obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
          exact (mem_filter.mp b.2).1
        · rw [filter_sum_fiber U f (fun x => (G x).toMultiset) y, Multiset.card_map]
          exact (G y).2
      left_inv := fun m => by
        apply Subtype.ext
        simp only [Sym.coe_mk, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
        exact sum_filter_fiber f m.1
      right_inv := fun G => by
        funext y
        apply Sym.ext
        apply Multiset.map_injective Subtype.val_injective
        simp only [Sym.coe_mk, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
        exact filter_sum_fiber U f (fun x => (G x).toMultiset) y }
  rw [Nat.card_congr e, Nat.card_pi]
  refine prod_congr rfl fun x _ => ?_
  rw [Sym.natCard_sym_eq_multichoose, Nat.card_eq_finsetCard]

end Finset

namespace Equiv.Perm

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- Two maps with the same fibre sizes differ by a permutation of their domain. -/
theorem exists_comp_eq {f g : α → β} (h : ∀ b, #{a | g a = b} = #{a | f a = b}) :
    ∃ σ : Equiv.Perm α, f ∘ σ = g := by
  have e : ∀ b, Nonempty ({a // g a = b} ≃ {a // f a = b}) := fun b => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]
    exact h b
  refine ⟨Equiv.ofFiberEquiv fun b => (e b).some, ?_⟩
  funext a
  exact Equiv.ofFiberEquiv_map _ a

/-- Composing with a permutation of the domain keeps the fibre sizes. -/
theorem card_filter_comp_eq (f : α → β) (σ : Equiv.Perm α) (b : β) :
    #{a | (f ∘ σ) a = b} = #{a | f a = b} :=
  card_equiv σ (by simp)

end Equiv.Perm

namespace Fintype

variable {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]

/-- The elements of a subtype with a property, counted in the ambient type. -/
theorem card_filter_subtype_val (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    #{a : {a // p a} | q a} = #{a | p a ∧ q a} := by
  rw [← card_subtype, ← card_subtype]
  exact card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q)

/-- Some map has fibres of the prescribed sizes, when these add up to the size of the domain. -/
theorem exists_card_fiber_eq (k : β → ℕ) (hk : ∑ b, k b = card α) :
    ∃ f : α → β, ∀ b, #{a | f a = b} = k b := by
  let e : α ≃ Σ b, Fin (k b) := equivOfCardEq (by simp [hk])
  refine ⟨fun a => (e a).1, fun b => ?_⟩
  rw [← card_subtype, card_congr (e.subtypeEquiv (q := fun p => p.1 = b) fun _ => Iff.rfl),
    card_congr (Equiv.sigmaSubtype b), card_fin]

variable [DecidableEq α]

/-- The permutations that preserve a map `f` number `∏ b, |f⁻¹(b)|!`. -/
theorem card_filter_comp_eq (f : α → β) :
    #{ψ : Equiv.Perm α | f ∘ ψ = f} = ∏ b, (#{a | f a = b}).factorial := by
  rw [← card_subtype, DomMulAct.stabilizer_card]
  exact Finset.prod_congr rfl fun b _ => by rw [card_subtype]

/-- The maps with fibres of the prescribed sizes `k b` number `|α|! / ∏ b, (k b)!`, multiplied
out. -/
theorem card_filter_card_fiber_mul_prod_factorial (k : β → ℕ) (hk : ∑ b, k b = card α) :
    #{f : α → β | ∀ b, #{a | f a = b} = k b} * ∏ b, (k b).factorial = (card α).factorial := by
  obtain ⟨f, hf⟩ := exists_card_fiber_eq k hk
  rw [← card_perm, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun ψ : Equiv.Perm α => f ∘ ψ)
      (t := {f : α → β | ∀ b, #{a | f a = b} = k b})]
  · rw [sum_const_nat (m := ∏ b, (k b).factorial)]
    intro g hg
    obtain ⟨σ, rfl⟩ := Equiv.Perm.exists_comp_eq (f := f) (g := g)
      fun b => by rw [(mem_filter.mp hg).2 b, hf b]
    rw [← Finset.prod_congr rfl fun b _ => congrArg Nat.factorial (hf b), ← card_filter_comp_eq f]
    refine Finset.card_equiv (Equiv.mulRight σ⁻¹) fun ψ => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul]
    constructor
    · intro h
      rw [← Function.comp_assoc, h]
      funext a; simp
    · intro h
      funext a
      have := congrFun h (σ a)
      simpa using this
  · intro ψ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro b
    rw [← hf b]
    exact Equiv.Perm.card_filter_comp_eq f ψ b

/-- The maps with fibres of the prescribed sizes `k b`, which add up to the size of the domain,
number the multinomial coefficient `|α|! / ∏ b, (k b)!`. -/
theorem card_filter_card_fiber_eq_multinomial (k : β → ℕ) (hk : ∑ b, k b = card α) :
    #{f : α → β | ∀ b, #{a | f a = b} = k b} = Nat.multinomial univ k := by
  have h := Nat.multinomial_spec univ k
  rw [hk, ← card_filter_card_fiber_mul_prod_factorial k hk, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_right (prod_pos fun b _ => Nat.factorial_pos _) h).symm

omit [DecidableEq α] in
/-- The maps with fibres of the prescribed sizes `k b`, which add up to the size of the domain,
number the multinomial coefficient `|α|! / ∏ b, (k b)!`, as the cardinality of a type. -/
theorem natCard_card_fiber_eq_multinomial (k : β → ℕ) (hk : ∑ b, k b = card α) :
    Nat.card {f : α → β // ∀ b, #{a | f a = b} = k b} = Nat.multinomial univ k := by
  classical
  rw [← card_filter_card_fiber_eq_multinomial k hk, Nat.card_eq_fintype_card, card_subtype]

omit [Fintype β] [DecidableEq α] in
/-- The value at an element of a family of maps on the classes of `c`, read in its class. -/
private theorem fiberwise_apply_mk (c : α → γ) (M : γ → β → ℕ)
    (g : ∀ x, {f : {a // c a = x} → β // ∀ y, #{a | f a = y} = M x y}) (x : γ)
    (a : {a // c a = x}) : (g (c a.1)).1 ⟨a.1, rfl⟩ = (g x).1 a := by
  obtain ⟨a, rfl⟩ := a
  rfl

omit [Fintype β] [DecidableEq α] in
/-- A map with `M x y` elements of class `x` and value `y` is, on each class `x`, a map with fibres
of the sizes `M x y`. -/
private def fiberwiseEquiv (c : α → γ) (M : γ → β → ℕ) :
    {g : α → β // ∀ x y, #{a | c a = x ∧ g a = y} = M x y} ≃
      ∀ x, {f : {a // c a = x} → β // ∀ y, #{a | f a = y} = M x y} where
  toFun g x := ⟨fun a => g.1 a.1, fun y =>
    (card_filter_subtype_val (fun a => c a = x) (fun a => g.1 a = y)).trans (g.2 x y)⟩
  invFun g := ⟨fun a => (g (c a)).1 ⟨a, rfl⟩, fun x y => by
    rw [← card_filter_subtype_val (fun a => c a = x) (fun a => (g (c a)).1 ⟨a, rfl⟩ = y)]
    simpa only [fiberwise_apply_mk] using (g x).2 y⟩
  left_inv _ := rfl
  right_inv g := by
    funext x
    ext a
    exact fiberwise_apply_mk c M g x a

omit [Fintype β] [DecidableEq α] in
/-- The maps `g` that send `M x y` elements of each class `{a | c a = x}` to each `y` are chosen
class by class: their number is the product over the classes `x` of the numbers of maps on the class
with fibres of the sizes `M x y`. -/
theorem natCard_card_fiber_fiber_eq_prod [Fintype γ] (c : α → γ) (M : γ → β → ℕ) :
    Nat.card {g : α → β // ∀ x y, #{a | c a = x ∧ g a = y} = M x y} =
      ∏ x, Nat.card {f : {a // c a = x} → β // ∀ y, #{a | f a = y} = M x y} := by
  rw [Nat.card_congr (fiberwiseEquiv c M), Nat.card_pi]

omit [DecidableEq α] in
/-- The maps `g` that send `M x y` elements of each class `{a | c a = x}` to each `y`, where the
rows of `M` add up to the sizes `d_x` of the classes, number `∏_x d_x! / ∏_y (M x y)!`. -/
theorem natCard_card_fiber_fiber_eq_prod_multinomial [Fintype γ] (c : α → γ) (M : γ → β → ℕ)
    (hM : ∀ x, ∑ y, M x y = #{a | c a = x}) :
    Nat.card {g : α → β // ∀ x y, #{a | c a = x ∧ g a = y} = M x y} =
      ∏ x, Nat.multinomial univ (M x) := by
  rw [natCard_card_fiber_fiber_eq_prod]
  refine Finset.prod_congr rfl fun x _ => natCard_card_fiber_eq_multinomial (M x) ?_
  rw [hM, card_subtype]

end Fintype
