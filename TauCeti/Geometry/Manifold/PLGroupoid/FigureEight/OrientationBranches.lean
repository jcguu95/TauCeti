/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationRecovery

/-!
# Positive transitions of the actual original affine chart branches

Every original sector, adjusted inherited-face, and boundary period branch has
an exact affine inverse and negative forward determinant. Their actual affine
coordinate transitions consequently have positive determinant. The full native
quotient orientation additionally requires matching these affine branches to a
positive PL decomposition on each true transition source, including all seams.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Original affine branches used by the actual native chart formulas. -/
inductive NativeOrientationBranch where
  | sector (c : Fin 2) (n : Fin 6)
  | face (f : Fin 4) (b : Bool)
  | boundary (b : Bool) (i : Fin 4) (n m : ℤ)

/-- The actual original forward affine branch after the native chart orientation adjustment. -/
def nativeOrientationForward : NativeOrientationBranch → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ))
  | .sector c n => originalSectorAffine c n
  | .face f b => nativeOrientedFaceAffine f b
  | .boundary b i n m => originalBoundaryAffine b i n m

/-- The exact original inverse affine branch in the same native model coordinates. -/
def nativeOrientationInverse : NativeOrientationBranch → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ))
  | .sector c n => originalSectorInverseAffine c n
  | .face f b => nativeOrientedFaceInverseAffine f b
  | .boundary b i n m => originalBoundaryInverseAffine b i n m

/-- Every actual original adjusted forward branch has negative determinant. -/
theorem nativeOrientationForward_det_neg (i : NativeOrientationBranch) :
    nativeAffineDet (nativeOrientationForward i) < 0 := by
  cases i with
  | sector _ _ =>
    rw [nativeOrientationForward, nativeAffineDet_originalSectorAffine]
    norm_num
  | face _ _ =>
    rw [nativeOrientationForward, nativeAffineDet_nativeOrientedFaceAffine]
    norm_num
  | boundary _ _ _ _ =>
    rw [nativeOrientationForward, nativeAffineDet_originalBoundaryAffine]
    norm_num

/-- The actual original forward and inverse branches compose to the identity on the whole native
real model. -/
theorem nativeOrientationForward_comp_inverse (i : NativeOrientationBranch) :
    (nativeOrientationForward i).comp (nativeOrientationInverse i) =
      ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  cases i with
  | sector c n => exact originalSectorAffine_comp_inverse c n
  | face f b => exact nativeOrientedFaceAffine_comp_inverse f b
  | boundary b i n m => exact originalBoundaryAffine_comp_inverse b i n m

/-- Every actual affine transition between the original adjusted chart branches has positive
determinant. -/
theorem nativeOrientationTransition_det_pos (i j : NativeOrientationBranch) :
    0 < nativeAffineDet ((nativeOrientationForward j).comp (nativeOrientationInverse i)) := by
  exact nativeAffineDet_transition_pos _ _ _ (nativeOrientationForward_det_neg i)
    (nativeOrientationForward_det_neg j) (nativeOrientationForward_comp_inverse i)

end TauCeti.FigureEight
