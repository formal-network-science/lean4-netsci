module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2

/-! # Products over the unordered pairs of a linearly ordered finite type

`Fintype.prod_sym2_eq`: a product over `Sym2 α` is the product over the pairs `s(a, b)` with
`b < a` and over the pairs `s(a, a)`, each unordered pair taken once. -/

@[expose] public section

open Finset

namespace Fintype

variable {α M : Type*} [Fintype α] [LinearOrder α] [CommMonoid M]

/-- A product over the unordered pairs is the product over the pairs `s(a, b)` with `b < a` and
over the diagonal pairs `s(a, a)`. -/
theorem prod_sym2_eq (f : Sym2 α → M) :
    ∏ x, f x = (∏ a, ∏ b with b < a, f s(a, b)) * ∏ a, f s(a, a) := by
  have hbij : ∏ x, f x = ∏ p ∈ ({p | p.2 ≤ p.1} : Finset (α × α)), f s(p.1, p.2) := by
    refine (Finset.prod_nbij' (fun p => s(p.1, p.2)) (fun x => (x.sup, x.inf)) ?_ ?_ ?_ ?_ ?_).symm
    · simp
    · intro x _
      induction x with
      | _ a c => simp
    · rintro ⟨a, c⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp [hp]
    · intro x _
      induction x with
      | _ a c =>
        rcases le_total a c with hac | hac
        · simp [hac, Sym2.eq_swap]
        · simp [hac]
    · intro _ _
      rfl
  rw [hbij, Finset.prod_filter, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hsplit : ∀ c, (if c ≤ a then f s(a, c) else 1) =
      (if c < a then f s(a, c) else 1) * (if c = a then f s(a, c) else 1) := by
    intro c
    rcases lt_trichotomy c a with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_left hlt, ite_eq_right hlt.ne, mul_one]
    · subst heq
      rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl c), ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (not_le.2 hgt), ite_eq_right (not_lt.2 hgt.le), ite_eq_right hgt.ne', one_mul]
  rw [Finset.prod_congr rfl fun c _ => hsplit c, Finset.prod_mul_distrib, Finset.prod_filter,
    Finset.prod_ite_eq']
  simp

end Fintype
