module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Reachability after one more edge

`SimpleGraph.reachable_sup_edge_iff`: the pairs of vertices joined by a walk in the graph `G` with
one more edge `s t`. -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

/-- A walk in `G` with one more edge `s t` either avoids the edge, or goes to one of its ends and
leaves from the other. -/
theorem reachable_sup_edge_iff :
    (G ⊔ edge s t).Reachable x y ↔ G.Reachable x y ∨
      (G.Reachable x s ∧ G.Reachable t y) ∨ (G.Reachable x t ∧ G.Reachable s y) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .inl .rfl
    | cons hadj _ ih =>
      rw [sup_adj, edge_adj] at hadj
      rcases hadj with hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
      · have h := hadj.reachable
        exact ih.imp h.trans (.imp (.imp_left h.trans) (.imp_left h.trans))
      · rcases ih with ih | ⟨-, h⟩ | ⟨-, h⟩
        exacts [.inr (.inl ⟨.rfl, ih⟩), .inr (.inl ⟨.rfl, h⟩), .inl h]
      · rcases ih with ih | ⟨-, h⟩ | ⟨-, h⟩
        exacts [.inr (.inr ⟨.rfl, ih⟩), .inl h, .inr (.inr ⟨.rfl, h⟩)]
  · have hst : (G ⊔ edge s t).Reachable s t := by
      by_cases h : s = t
      · exact h ▸ .rfl
      · exact Adj.reachable (by simp [edge_adj, h])
    have key {a b : V} (h : G.Reachable a b) : (G ⊔ edge s t).Reachable a b := h.mono le_sup_left
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [key h, (key h₁).trans (hst.trans (key h₂)), (key h₁).trans (hst.symm.trans (key h₂))]

end SimpleGraph
