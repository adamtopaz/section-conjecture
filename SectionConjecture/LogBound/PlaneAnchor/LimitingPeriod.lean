import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertibility of the limiting period matrix

Order the cycles and the forms independently. The diagonal blocks pair waist
cycles with residue flows, component cycles with component forms, and graph
cycles with jumps. No control of the entries below the diagonal is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix

variable {I J K n : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype n] [DecidableEq n]

private theorem isUnit_of_upper_right_zero (A : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (hz : A.toBlocks₁₂ = 0) (hl : IsUnit A.toBlocks₁₁) (hr : IsUnit A.toBlocks₂₂) :
    IsUnit A := by
  rw [isUnit_iff_isUnit_det, ← fromBlocks_toBlocks A, hz, det_fromBlocks_zero₁₂]
  exact (A.toBlocks₁₁.isUnit_iff_isUnit_det.mp hl).mul
    (A.toBlocks₂₂.isUnit_iff_isUnit_det.mp hr)

/-- The three diagonal pairings suffice for invertibility in the original coordinates. -/
theorem isUnit_limiting_period (M : Matrix n n ℂ) (e e' : n ≃ I ⊕ (J ⊕ K))
    (hIJ : ∀ i j, M (e.symm (.inl i)) (e'.symm (.inr (.inl j))) = 0)
    (hIK : ∀ i k, M (e.symm (.inl i)) (e'.symm (.inr (.inr k))) = 0)
    (hJK : ∀ j k, M (e.symm (.inr (.inl j))) (e'.symm (.inr (.inr k))) = 0)
    (hI : IsUnit (reindex e e' M).toBlocks₁₁)
    (hJ : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₁₁)
    (hK : IsUnit (reindex e e' M).toBlocks₂₂.toBlocks₂₂) :
    IsUnit M := by
  apply (isUnit_submatrix_equiv e.symm e'.symm).mp
  refine isUnit_of_upper_right_zero (reindex e e' M) ?_ hI ?_
  · apply Matrix.ext
    rintro i (j | k)
    · exact hIJ i j
    · exact hIK i k
  · exact isUnit_of_upper_right_zero _ (Matrix.ext hJK) hJ hK

/-- A rational perfect pairing stays invertible after the waist integral contributes 2πi. -/
theorem isUnit_waist_pairing {D : Matrix I I ℚ} (hD : IsUnit D) :
    IsUnit ((2 * Real.pi * Complex.I) • D.map (algebraMap ℚ ℂ)) := by
  have h : IsUnit (2 * Real.pi * Complex.I) := isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  rw [Algebra.smul_def]
  exact (h.map (algebraMap ℂ (Matrix I I ℂ))).mul (hD.map (algebraMap ℚ ℂ).mapMatrix)

end SectionConjecture.LogBound.PlaneAnchor
