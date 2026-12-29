/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationChartFlip

/-!
# Exact real-coordinate changes of the original oriented native charts

The affine model change agrees with the actual native half-space homeomorphism
and its inverse. The actual adjusted chart and inverse keep their original
quotient values, with only this involutive tangential coordinate change.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The genuine affine real-coordinate change of every original native chart. -/
def nativeOrientationAffine : NativeChartIndex → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ))
  | .inl (.face f _ _) => nativeFaceOrientationChange f
  | _ => ContinuousAffineMap.id ℝ _

/-- The actual half-space chart adjustment is exactly the specified original affine real-coordinate
change. -/
theorem nativeOrientationHomeomorph_val (i : NativeChartIndex) (q : NativeHalfSpace) :
    (nativeOrientationHomeomorph i q).val = nativeOrientationAffine i q.val := by
  cases i with
  | inl i =>
    cases i with
    | body _ _ => rfl
    | edge _ _ _ _ _ _ _ => rfl
    | face f _ _ =>
      by_cases hf : f = 3 <;> simp [nativeOrientationHomeomorph, nativeOrientationAffine,
        nativeFaceOrientationChange, hf, nativeTangentialSwapHomeomorph,
          nativeTangentialSwapAffine_apply]
  | inr _ => rfl

/-- The original half-space adjustment inverse is the same actual affine involution. -/
theorem nativeOrientationHomeomorph_symm_val (i : NativeChartIndex) (q : NativeHalfSpace) :
    ((nativeOrientationHomeomorph i).symm q).val = nativeOrientationAffine i q.val := by
  cases i with
  | inl i =>
    cases i with
    | body _ _ => rfl
    | edge _ _ _ _ _ _ _ => rfl
    | face f _ _ =>
      by_cases hf : f = 3 <;> simp [nativeOrientationHomeomorph, nativeOrientationAffine,
        nativeFaceOrientationChange, hf, nativeTangentialSwapHomeomorph,
          nativeTangentialSwapAffine_apply]
  | inr _ => rfl

/-- Each actual real-coordinate adjustment is involutive on the entire native real model. -/
theorem nativeOrientationAffine_involutive (i : NativeChartIndex) (q : (ℝ × ℝ) × ℝ) :
    nativeOrientationAffine i (nativeOrientationAffine i q) = q := by
  cases i with
  | inl i =>
    cases i with
    | body _ _ => rfl
    | edge _ _ _ _ _ _ _ => rfl
    | face f _ _ =>
      by_cases hf : f = 3 <;> simp [nativeOrientationAffine, nativeFaceOrientationChange, hf,
        nativeTangentialSwapAffine_apply]
  | inr _ => rfl

/-- The true original quotient chart value after adjustment is the actual half-space coordinate
change. -/
theorem nativeOrientedChart_apply (i : NativeChartIndex) (q : CompactCore) :
    nativeOrientedChart i q = nativeOrientationHomeomorph i (nativeChart i q) := rfl

/-- The true original quotient inverse after adjustment uses the actual inverse half-space change.
-/
theorem nativeOrientedChart_symm_apply (i : NativeChartIndex) (q : NativeHalfSpace) :
    (nativeOrientedChart i).symm q = (nativeChart i).symm ((nativeOrientationHomeomorph i).symm q)
      := rfl

/-- The adjusted original target is precisely the inverse image under the genuine coordinate change.
-/
theorem nativeOrientedChart_target (i : NativeChartIndex) :
    (nativeOrientedChart i).target = (nativeOrientationHomeomorph i).symm ⁻¹' (nativeChart i).target
      := by
  change univ ∩ (nativeOrientationHomeomorph i).symm ⁻¹' (nativeChart i).target = _
  simp

end TauCeti.FigureEight
