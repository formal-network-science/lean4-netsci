module

public import Mathlib.Data.Multiset.MapFold

/-! # Multisets with equal images under related maps

`Multiset.map_eq_map_of_imp`: two multisets whose images under `l` and `l'` agree have the same
images under every pair of maps `h` and `h'` that `l` and `l'` determine. -/

@[expose] public section

/-- If the images of `s` and `t` under `l` and `l'` agree, and `h a = h' b` whenever `l a = l' b`,
then the images under `h` and `h'` agree. -/
theorem Multiset.map_eq_map_of_imp {α β γ δ : Type*} {s : Multiset α} {t : Multiset β}
    {l : α → γ} {l' : β → γ} {h : α → δ} {h' : β → δ} (hst : s.map l = t.map l')
    (H : ∀ a ∈ s, ∀ b ∈ t, l a = l' b → h a = h' b) : s.map h = t.map h' := by
  rw [← rel_eq, rel_map] at hst ⊢
  exact hst.mono H
