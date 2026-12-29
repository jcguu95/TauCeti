/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OriginalNativeBranches
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationModelChange

/-!
# Genuine inverse branches after original native orientation adjustment

Take affine preimages of the original convex inverse cells and precompose the
exact original inverse weights with the actual involutive coordinate change.
They cover every adjusted target and recover the same original quotient point.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Actual original inverse cells in the adjusted native model coordinates. -/
def nativeOrientedCell (j : NativeChartIndex) (k : NativeOriginalBranch j) : Set ((ℝ × ℝ) × ℝ) :=
  nativeOrientationAffine j ⁻¹' nativeOriginalCell j k

/-- Exact original inverse weights after the genuine native chart coordinate adjustment. -/
def nativeOrientedWeights (j : NativeChartIndex) (k : NativeOriginalBranch j) :
    ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (nativeOriginalWeights j k).comp (nativeOrientationAffine j)

/-- Every genuine adjusted inverse cell retains its original convex polyhedral structure. -/
theorem isConvexPolyhedron_nativeOrientedCell (j : NativeChartIndex) (k : NativeOriginalBranch j) :
    TauCeti.IsConvexPolyhedron (nativeOrientedCell j k) :=
  (isConvexPolyhedron_nativeOriginalCell j k).preimage (nativeOrientationAffine j)

/-- The original adjusted inverse cells cover every true target of the adjusted native atlas. -/
theorem nativeOrientedCell_cover (j : NativeChartIndex) (q : NativeHalfSpace)
    (hq : q ∈ (nativeOrientedChart j).target) : q.val ∈ ⋃ k, nativeOrientedCell j k := by
  rw [nativeOrientedChart_target] at hq
  obtain ⟨k, hk⟩ := mem_iUnion.mp (nativeOriginalCell_cover j ((nativeOrientationHomeomorph j).symm
    q) hq)
  rw [nativeOrientationHomeomorph_symm_val] at hk
  exact mem_iUnion.mpr ⟨k, hk⟩

/-- Every genuine adjusted inverse branch retains the original tetrahedron representative and exact
same quotient inverse. -/
theorem nativeOrientedChart_inverse_branch (j : NativeChartIndex) (k : NativeOriginalBranch j)
    (q : NativeHalfSpace) (hq : q ∈ (nativeOrientedChart j).target) (hc : q.val ∈ nativeOrientedCell
      j k) :
    ∃ x : Pieces, x.1 = nativeOriginalBool j k ∧ (x.2.val.weights : Fin 4 → ℝ) =
      nativeOrientedWeights j k q.val ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = (nativeOrientedChart j).symm q :=
        by
  rw [nativeOrientedChart_target] at hq
  have hc' : ((nativeOrientationHomeomorph j).symm q).val ∈ nativeOriginalCell j k := by
    rw [nativeOrientationHomeomorph_symm_val]
    exact hc
  obtain ⟨x, hb, hw, hx⟩ := nativeChart_original_inverse_branch j k ((nativeOrientationHomeomorph
    j).symm q) hq hc'
  rw [nativeOrientationHomeomorph_symm_val] at hw
  exact ⟨x, hb, hw, hx⟩

end TauCeti.FigureEight
