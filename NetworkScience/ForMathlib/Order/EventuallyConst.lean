module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Monotone.Basic

/-! # Sequences that stop changing

A sequence in a finite type is constant from some index on, when each step keeps the element or
strictly increases a function of it (`exists_forall_ge_eq_of_eq_or_lt`). When each step keeps the
element or strictly lowers a natural number, and nothing changes after a step that keeps the
element, the sequence is constant after at most as many steps as the number at the start
(`succ_eq_or_add_le_of_eq_or_lt`). -/

@[expose] public section

variable {α β : Type*} {X : ℕ → α}

/-- A sequence in a finite type, in which each step keeps the element or strictly increases a
function of it, is constant from some index on: an element that differs from an earlier one has a
larger value, so if the sequence never stopped changing, infinitely many elements would occur. -/
theorem exists_forall_ge_eq_of_eq_or_lt [Finite α] [Preorder β] {f : α → β}
    (hX : ∀ t, X (t + 1) = X t ∨ f (X t) < f (X (t + 1))) : ∃ τ, ∀ t ≥ τ, X t = X τ := by
  have key : ∀ s t, s ≤ t → X t = X s ∨ f (X s) < f (X t) := fun s t hst => by
    induction t, hst using Nat.le_induction with
    | base => exact .inl rfl
    | succ t _ ih =>
      rcases hX t with h | h
      · rwa [h]
      · exact .inr (ih.elim (fun ht => ht ▸ h) h.trans')
  by_contra! h
  choose next hle hne using h
  have hmono : StrictMono (f ∘ fun n => X (next^[n] 0)) := strictMono_nat_of_lt_succ fun n => by
    simp only [Function.comp_apply, Function.iterate_succ_apply']
    exact (key _ _ (hle _)).resolve_left (hne _)
  exact not_injective_infinite_finite _ hmono.injective.of_comp

/-- When each step of a sequence keeps the element or strictly lowers a natural number, and nothing
changes after a step that keeps the element, then the step `k` keeps the element or the number has
gone down by at least `k + 1`. -/
theorem succ_eq_or_add_le_of_eq_or_lt {f : α → ℕ}
    (hX : ∀ k, X (k + 1) = X k ∨ f (X (k + 1)) < f (X k))
    (hstop : ∀ k, X (k + 1) = X k → X (k + 2) = X (k + 1)) (k : ℕ) :
    X (k + 1) = X k ∨ f (X (k + 1)) + (k + 1) ≤ f (X 0) := by
  induction k with
  | zero => exact hX 0
  | succ k ih => exact ih.elim (.inl <| hstop k ·) fun h => (hX (k + 1)).imp_right fun _ => by omega
