module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # The spectrum of a matrix and its eigenvectors

`Matrix.mem_spectrum_iff_exists_mulVec_eq`: the spectrum of a square matrix over a field is the set
of the scalars that have an eigenvector, stated for `Matrix.mulVec`. -/

@[expose] public section

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] {A : Matrix n n K} {μ : K}

/-- A scalar is in the spectrum of a matrix exactly when it has an eigenvector. -/
theorem mem_spectrum_iff_exists_mulVec_eq :
    μ ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine ⟨fun h => ?_, fun ⟨v, hv, h⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hv⟩

end Matrix
