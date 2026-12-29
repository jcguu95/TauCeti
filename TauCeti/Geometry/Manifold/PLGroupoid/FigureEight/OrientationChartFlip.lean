/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationDeterminants
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationMatrix

/-!
# Original native chart changes for coherent PL orientation

Swapping the two tangential coordinates preserves the actual half-space and its
boundary height. Apply this change only to inherited-face charts with missing
vertex 0, 1, or 2. Every original forward affine branch then has negative
determinant in the same fixed coordinates. Positive actual transition pieces
and the complete PL orientation construction remain separate requirements.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Exchange only the actual native tangential coordinates, preserving the boundary height. -/
def nativeTangentialSwapAffine : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  let p0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let p1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let ph := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  ((p1.prod p0).prod ph).toContinuousAffineMap

/-- The actual original tangential exchange has its unchanged boundary-normal coordinate. -/
theorem nativeTangentialSwapAffine_apply (q : (ℝ × ℝ) × ℝ) :
    nativeTangentialSwapAffine q = ((q.1.2, q.1.1), q.2) := rfl

/-- The actual tangential exchange reverses the native model orientation. -/
theorem nativeAffineDet_nativeTangentialSwapAffine : nativeAffineDet nativeTangentialSwapAffine = -1
    := by
  simp only [nativeAffineDet, Matrix.det_fin_three, nativeAffineMatrix_apply,
    nativeTangentialSwapAffine_apply]
  norm_num [nativeCoordinateValues, nativeCoordinateVector]

/-- The actual inherited-face chart adjustment on the common real native model. -/
def nativeFaceOrientationChange (f : Fin 4) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  if f = 3 then ContinuousAffineMap.id ℝ _ else nativeTangentialSwapAffine

/-- The adjusted original inherited-face affine branch in the same native model. -/
def nativeOrientedFaceAffine (f : Fin 4) (b : Bool) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (nativeFaceOrientationChange f).comp (originalFaceAffine f b)

/-- Both original affine branches of every adjusted inherited-face chart now have determinant minus
one. -/
theorem nativeAffineDet_nativeOrientedFaceAffine (f : Fin 4) (b : Bool) :
    nativeAffineDet (nativeOrientedFaceAffine f b) = -1 := by
  rw [nativeOrientedFaceAffine, nativeAffineDet_comp, nativeAffineDet_originalFaceAffine]
  by_cases hf : f = 3
  · simp [nativeFaceOrientationChange, hf, nativeAffineDet_id]
  · simp [nativeFaceOrientationChange, hf, nativeAffineDet_nativeTangentialSwapAffine]

/-- The actual tangential exchange is a homeomorphism of the original native half-space itself. -/
def nativeTangentialSwapHomeomorph : NativeHalfSpace ≃ₜ NativeHalfSpace where
  toFun q := ⟨((q.val.1.2, q.val.1.1), q.val.2), q.property⟩
  invFun q := ⟨((q.val.1.2, q.val.1.1), q.val.2), q.property⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Adjust only the original inherited-face charts which have the other affine orientation sign. -/
def nativeOrientationHomeomorph : NativeChartIndex → (NativeHalfSpace ≃ₜ NativeHalfSpace)
  | .inl (.face f _ _) => if f = 3 then Homeomorph.refl _ else nativeTangentialSwapHomeomorph
  | _ => Homeomorph.refl _

/-- Every original native chart adjustment preserves the actual boundary height. -/
theorem nativeOrientationHomeomorph_height (i : NativeChartIndex) (q : NativeHalfSpace) :
    (nativeOrientationHomeomorph i q).val.2 = q.val.2 := by
  cases i with
  | inl i =>
    cases i with
    | body _ _ => rfl
    | edge _ _ _ _ _ _ _ => rfl
    | face f _ _ =>
      by_cases hf : f = 3 <;> simp [nativeOrientationHomeomorph, hf, nativeTangentialSwapHomeomorph]
  | inr _ => rfl

/-- The adjusted actual native chart on the same original compact-core quotient. -/
def nativeOrientedChart (i : NativeChartIndex) : OpenPartialHomeomorph CompactCore NativeHalfSpace
    :=
  (nativeChart i).trans (nativeOrientationHomeomorph i).toOpenPartialHomeomorph

/-- Each adjusted native chart has precisely its original quotient source. -/
theorem nativeOrientedChart_source (i : NativeChartIndex) : (nativeOrientedChart i).source =
    (nativeChart i).source := by
  change (nativeChart i).source ∩ (nativeChart i) ⁻¹' univ = (nativeChart i).source
  simp

/-- Every original compact-core point retains its actual chart coverage after orientation
adjustment. -/
theorem nativeOrientedChart_cover (q : CompactCore) : ∃ i, q ∈ (nativeOrientedChart i).source := by
  obtain ⟨i, hi⟩ := nativeChart_cover q
  exact ⟨i, (nativeOrientedChart_source i).symm ▸ hi⟩

end TauCeti.FigureEight
