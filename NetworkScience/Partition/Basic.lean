module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Partitions into labelled blocks

A partition of the vertices `V` into blocks labelled by `β` is a map `b : V → β`, the block of each
vertex. The labels need not all be used: a block may be empty, as in the models that fix the
number of blocks and let some of them hold no vertex.

* `blockSize b r`: the number `n_r` of vertices in block `r`, and `sum_blockSize`, `∑_r n_r = N`.
* `blockSize_comp`: merging the blocks by `c : β → γ` adds up their sizes, as the levels of a
  nested partition do. -/

@[expose] public section

open Finset

namespace NetworkScience

variable {V β γ : Type*} [Fintype V] [DecidableEq β]

/-- The size `n_r` of block `r`: the number of vertices that `b` puts in `r`. -/
def blockSize (b : V → β) (r : β) : ℕ := #{i | b i = r}

theorem blockSize_eq_card (b : V → β) (r : β) : blockSize b r = Nat.card {i // b i = r} := by
  rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_blockSize [Fintype β] (b : V → β) : ∑ r, blockSize b r = Fintype.card V := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := b) (t := univ) (fun _ _ => mem_univ _)]
  rfl

/-- Merging the blocks by `c` adds up their sizes. -/
theorem blockSize_comp [Fintype β] [DecidableEq γ] (b : V → β) (c : β → γ) (t : γ) :
    blockSize (c ∘ b) t = ∑ r with c r = t, blockSize b r := by
  rw [blockSize, card_eq_sum_card_fiberwise (f := b) (t := {r | c r = t})
    (fun i hi => by simpa using hi)]
  refine sum_congr rfl fun r hr => ?_
  rw [blockSize, filter_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, and_iff_right_iff_imp]
  rintro rfl
  simpa using hr

end NetworkScience
