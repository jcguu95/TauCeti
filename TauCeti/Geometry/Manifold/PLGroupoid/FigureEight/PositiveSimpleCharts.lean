/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveAffineTransitions
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientedBranchCoordinates

/-!
# Actual positive native transitions to body and inherited-face charts

All supplied original body, face, six-sector edge, and boundary inverse charts
retain their actual quotient representatives. The adjusted original target
body and face formulas are genuinely affine on each original tetrahedron tag.
The previously certified exact inverse maps prove strict positivity of each
actual affine transition, including every inherited-face seam.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Select precisely the corresponding chart of the full original native atlas. -/
def nativeSimpleIndex : NativeSimpleIndex → NativeChartIndex
  | .body b p => .inl (.body b p)
  | .face f δ p => .inl (.face f δ p)

/-- The selected full native chart is the same actual original body or face chart. -/
theorem nativeChart_nativeSimpleIndex (j : NativeSimpleIndex) : nativeChart (nativeSimpleIndex j) =
    nativeSimpleChart j := by
  cases j <;> rfl

/-- Original adjusted body or face affine forward weights. -/
def nativeOrientedSimpleForward (j : NativeSimpleIndex) (b : Bool) : (Fin 4 → ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)
    :=
  (nativeOrientationAffine (nativeSimpleIndex j)).comp (nativeSimpleForward j b)

/-- The actual original affine orientation branch of a body or face forward formula. -/
def nativeSimpleOrientationBranch : NativeSimpleIndex → Bool → NativeOrientationBranch
  | .body _ _, _ => .sector 0 0
  | .face f _ _, b => .face f b

/-- The adjusted original target forward formula in independent coordinates is the certified
original affine branch. -/
theorem nativeOrientedSimpleForward_comp_weights (j : NativeSimpleIndex) (b : Bool) :
    (nativeOrientedSimpleForward j b).comp originalWeightsAffine =
      nativeOrientationForward (nativeSimpleOrientationBranch j b) := by
  apply ContinuousAffineMap.ext
  intro q
  cases j <;> rfl

/-- Every true adjusted source representative retains the original adjusted affine body or face
forward formula. -/
theorem nativeOrientedSimpleChart_source_mk (j : NativeSimpleIndex) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeOrientedChart
      (nativeSimpleIndex j)).source) :
    (nativeOrientedChart (nativeSimpleIndex j) (Quotient.mk _ x)).val =
      nativeOrientedSimpleForward j x.1 x.2.val.weights := by
  rw [nativeOrientedChart_source, nativeChart_nativeSimpleIndex] at hx
  rw [nativeOrientedChart_apply, nativeOrientationHomeomorph_val, nativeChart_nativeSimpleIndex,
    nativeSimpleChart_source_mk j x hx]
  rfl

/-- Each actual full inverse branch followed by a true adjusted body or face branch is the certified
original affine transition. -/
theorem nativeOrientedSimpleForward_comp_inverse (i : NativeChartIndex) (k : NativeOriginalBranch i)
    (j : NativeSimpleIndex) :
    (nativeOrientedSimpleForward j (nativeOriginalBool i k)).comp (nativeOrientedWeights i k) =
      (nativeOrientationForward (nativeSimpleOrientationBranch j (nativeOriginalBool i k))).comp
        (nativeOrientationInverse (nativeOriginalOrientationBranch i k)) := by
  apply ContinuousAffineMap.ext
  intro q
  change nativeOrientedSimpleForward j (nativeOriginalBool i k) (nativeOrientedWeights i k q) = _
  rw [← originalWeightsAffine_nativeOrientationInverse i k q]
  exact congrArg (fun A => A (nativeOrientationInverse (nativeOriginalOrientationBranch i k) q))
    (nativeOrientedSimpleForward_comp_weights j (nativeOriginalBool i k))

/-- Every actual adjusted native transition to a body or inherited-face chart is positive PL on its
true model source. -/
theorem isPositivePLOn_nativeOrientedTransition_to_simple (i : NativeChartIndex) (j :
    NativeSimpleIndex) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘
        ((nativeOrientedChart i).symm.trans (nativeOrientedChart (nativeSimpleIndex j))) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
        ((nativeOrientedChart i).symm.trans (nativeOrientedChart (nativeSimpleIndex j))).source ∩
          range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  apply isPositivePLOn_transition_of_affine_inverse_branches (nativeOrientedChart i)
    (nativeOrientedChart (nativeSimpleIndex j)) (nativeOrientedCell i)
      (isConvexPolyhedron_nativeOrientedCell i)
    _ (nativeOriginalBool i) (nativeOrientedWeights i) (nativeOrientedChart_inverse_branch i)
    (nativeOrientedSimpleForward j) (nativeOrientedSimpleChart_source_mk j)
  · intro k
    rw [nativeOrientedSimpleForward_comp_inverse]
    exact nativeOrientationTransition_det_pos _ _
  · rintro r ⟨q, hq, rfl⟩
    exact nativeOrientedCell_cover i q hq

end TauCeti.FigureEight
