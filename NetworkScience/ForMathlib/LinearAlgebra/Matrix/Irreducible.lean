module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-! # The positive entries of a nonnegative matrix and of its powers

Which entries of the powers of a nonnegative matrix are positive depends only on the graph of the
positive entries of the matrix (`Matrix.pow_apply_pos_map`). The matrix is irreducible exactly when
one step or more of this graph lead from each index to each index
(`Matrix.isIrreducible_iff_transGen`). -/

@[expose] public section

namespace Matrix

open Relation

section Powers

variable {n n' R R' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
variable [Semiring R'] [LinearOrder R'] [IsStrictOrderedRing R']
variable {A : Matrix n n R} {B : Matrix n' n' R'} {m : ℕ} {i j : n}

/-- An entry of the power `m + 1` is positive exactly when a positive entry of the power `m` is
followed by a positive entry of the matrix. -/
theorem pow_succ_apply_pos_iff (hA : ∀ i j, 0 ≤ A i j) :
    0 < (A ^ (m + 1)) i j ↔ ∃ l, 0 < (A ^ m) i l ∧ 0 < A l j := by
  have hm := pow_apply_nonneg hA m
  rw [pow_succ, Matrix.mul_apply,
    Finset.sum_pos_iff_of_nonneg fun l _ => mul_nonneg (hm i l) (hA l j)]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun l => ⟨fun h => ⟨(hm i l).lt_of_ne ?_, (hA l j).lt_of_ne ?_⟩,
    fun h => mul_pos h.1 h.2⟩
  all_goals exact fun h0 => by simp [← h0] at h

/-- A map of the indices that sends the positive entries of `A` to positive entries of `B` sends the
positive entries of a power of `A` to positive entries of the same power of `B`. -/
theorem pow_apply_pos_map (g : n → n') (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, 0 < A i j → 0 < B (g i) (g j)) (hm : 0 < (A ^ m) i j) :
    0 < (B ^ m) (g i) (g j) := by
  induction m generalizing j with
  | zero =>
    obtain rfl : i = j := by
      by_contra hij
      simp [one_apply_ne hij] at hm
    simp
  | succ m ih =>
    obtain ⟨l, h₁, h₂⟩ := (pow_succ_apply_pos_iff hA).1 hm
    exact (pow_succ_apply_pos_iff hB).2 ⟨g l, ih h₁, h l j h₂⟩

end Powers

variable {n R : Type*} [Ring R] [LinearOrder R] {A : Matrix n n R}

/-- A nonnegative matrix is irreducible exactly when one step or more with positive entries lead
from each index to each index. -/
theorem isIrreducible_iff_transGen (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, TransGen (fun a b => 0 < A a b) i j := by
  let := toQuiver A
  refine ⟨fun h i j => ?_, fun h => ⟨hA, fun i j => ?_⟩⟩
  · obtain ⟨p, hp⟩ := h.connected i j
    cases p with
    | nil => simp at hp
    | cons p e =>
      refine .tail' ?_ e.down
      clear hp e
      induction p with
      | nil => exact .refl
      | cons _ e ih => exact ih.tail e.down
  · change ∃ p : Quiver.Path i j, 0 < p.length
    induction h i j with
    | single h => exact ⟨Quiver.Hom.toPath ⟨h⟩, by simp⟩
    | tail _ h ih => exact ⟨ih.choose.cons ⟨h⟩, by simp⟩

/-- A nonnegative matrix without zero rows is irreducible exactly when each index can be reached
from each index in the graph of its positive entries. -/
theorem isIrreducible_iff_reflTransGen (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∃ j, 0 < A i j) :
    A.IsIrreducible ↔ ∀ i j, ReflTransGen (fun a b => 0 < A a b) i j := by
  rw [isIrreducible_iff_transGen hA]
  refine ⟨fun h i j => (h i j).to_reflTransGen, fun h i j => ?_⟩
  obtain ⟨l, hl⟩ := hrow i
  exact .head' hl (h l j)

end Matrix
