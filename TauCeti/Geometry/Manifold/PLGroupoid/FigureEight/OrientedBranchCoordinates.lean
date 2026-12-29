/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientedNativeBranches
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationBranches

/-!
# Exact affine coordinates of the actual oriented native inverse branches

Every actual adjusted inverse branch is the previously certified original
three-coordinate affine inverse. Recovering its original fourth weight uses
the proved total-one identity, without restrictions to an artificial carrier.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual original affine orientation branch of each full native inverse cell. -/
def nativeOriginalOrientationBranch : (j : NativeChartIndex) → NativeOriginalBranch j →
    NativeOrientationBranch
  | .inl (.body _ _), _ => .sector 0 0
  | .inl (.face f _ _), b => .face f b
  | .inl (.edge c _ _ _ _ _ _), n => .sector c n
  | .inr _, k => .boundary k.1 k.2.1 (nativeBoundaryPeriod k.2.2.1) (nativeBoundaryPeriod k.2.2.2)

/-- All original native affine inverse weights retain total one on the entire real model. -/
theorem nativeOriginalWeights_total (j : NativeChartIndex) (k : NativeOriginalBranch j) (q : (ℝ × ℝ)
    × ℝ) :
    ∑ v, nativeOriginalWeights j k q v = 1 := by
  cases j with
  | inl j =>
    cases j with
    | body _ _ => exact nativeSectorWeightsAffine_total 0 0 q
    | face f _ _ => exact nativeFaceWeightsAffine_total f k q
    | edge c _ _ _ _ _ _ => exact nativeSectorWeightsAffine_total c k q
  | inr _ => exact boundarySectorWeightsAffine_total _ _ _ _ q

/-- All actual adjusted affine inverse weights retain total one globally. -/
theorem nativeOrientedWeights_total (j : NativeChartIndex) (k : NativeOriginalBranch j) (q : (ℝ × ℝ)
    × ℝ) :
    ∑ v, nativeOrientedWeights j k q v = 1 :=
  nativeOriginalWeights_total j k (nativeOrientationAffine j q)

/-- Every genuine adjusted inverse is the certified original affine inverse in the same three
independent coordinates. -/
theorem nativeOrientationInverse_originalCoordinates (j : NativeChartIndex) (k :
    NativeOriginalBranch j) :
    nativeOrientationInverse (nativeOriginalOrientationBranch j k) =
      originalCoordinatesCLM.toContinuousAffineMap.comp (nativeOrientedWeights j k) := by
  apply ContinuousAffineMap.ext
  intro q
  cases j with
  | inl j =>
    cases j with
    | body _ _ => rfl
    | face _ _ _ => rfl
    | edge _ _ _ _ _ _ _ => rfl
  | inr _ => rfl

/-- The certified original affine inverse recovers exactly the actual adjusted original weights,
including the fourth vertex. -/
theorem originalWeightsAffine_nativeOrientationInverse (j : NativeChartIndex) (k :
    NativeOriginalBranch j)
    (q : (ℝ × ℝ) × ℝ) :
    originalWeightsAffine (nativeOrientationInverse (nativeOriginalOrientationBranch j k) q) =
      nativeOrientedWeights j k q := by
  rw [nativeOrientationInverse_originalCoordinates]
  exact originalWeightsAffine_originalCoordinatesCLM _ (nativeOrientedWeights_total j k q)

end TauCeti.FigureEight
