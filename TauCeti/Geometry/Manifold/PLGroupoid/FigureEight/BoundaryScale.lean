/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBoundaryModel
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeAffine

/-!
# Native radial scaling of actual local boundary charts

At height h = 3/4 - radius the original transverse scale is 1 + 4h.
Scaling the actual local torus lift by this positive factor is a homeomorphism
of the same half-space. Its composition with the genuine core boundary chart
uses the scale required by the original barycentric development. Native PL
compatibility is not inferred from the homeomorphism alone.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The original transverse scale is positive throughout the existing half-space. -/
theorem boundaryScale_pos (q : NativeHalfSpace) : 0 < 1 + 4 * q.val.2 := by
  have hq : 0 ≤ q.val.2 := q.property
  linarith

/-- Scale actual local tangential lifts by the native transverse mass, retaining inward height. -/
def boundaryScaleHomeomorph : NativeHalfSpace ≃ₜ NativeHalfSpace where
  toFun q := ⟨(((1 + 4 * q.val.2) * q.val.1.1, (1 + 4 * q.val.2) * q.val.1.2), q.val.2), q.property⟩
  invFun q := ⟨((q.val.1.1 / (1 + 4 * q.val.2), q.val.1.2 / (1 + 4 * q.val.2)), q.val.2),
    q.property⟩
  left_inv q := by
    apply Subtype.ext
    have hn := (boundaryScale_pos q).ne'
    apply Prod.ext
    · apply Prod.ext <;> dsimp <;> field_simp
    · rfl
  right_inv q := by
    apply Subtype.ext
    have hn := (boundaryScale_pos q).ne'
    apply Prod.ext
    · apply Prod.ext <;> dsimp <;> field_simp
    · rfl
  continuous_toFun := by
    have hh : Continuous (fun q : NativeHalfSpace => q.val.2) := continuous_snd.comp
      continuous_subtypeVal
    have h0 : Continuous (fun q : NativeHalfSpace => q.val.1.1) := continuous_fst.comp
      (continuous_fst.comp continuous_subtypeVal)
    have h1 : Continuous (fun q : NativeHalfSpace => q.val.1.2) := continuous_snd.comp
      (continuous_fst.comp continuous_subtypeVal)
    have hs : Continuous (fun q : NativeHalfSpace => 1 + 4 * q.val.2) := continuous_const.add
      (continuous_const.mul hh)
    exact (((hs.mul h0).prodMk (hs.mul h1)).prodMk hh).subtype_mk _
  continuous_invFun := by
    have hh : Continuous (fun q : NativeHalfSpace => q.val.2) := continuous_snd.comp
      continuous_subtypeVal
    have h0 : Continuous (fun q : NativeHalfSpace => q.val.1.1) := continuous_fst.comp
      (continuous_fst.comp continuous_subtypeVal)
    have h1 : Continuous (fun q : NativeHalfSpace => q.val.1.2) := continuous_snd.comp
      (continuous_fst.comp continuous_subtypeVal)
    have hs : Continuous (fun q : NativeHalfSpace => 1 + 4 * q.val.2) := continuous_const.add
      (continuous_const.mul hh)
    exact (((h0.div hs (fun q => (boundaryScale_pos q).ne')).prodMk
      (h1.div hs (fun q => (boundaryScale_pos q).ne'))).prodMk hh).subtype_mk _

/-- Actual native transverse scaling leaves the genuine inward height unchanged. -/
theorem boundaryScaleHomeomorph_height (q : NativeHalfSpace) : (boundaryScaleHomeomorph q).val.2 =
    q.val.2 := rfl

/-- The actual scaled boundary chart image in the same native half-space. -/
def boundaryScaledRegion (a b : ℝ) : Set NativeHalfSpace := boundaryScaleHomeomorph ''
    boundaryModelRegion a b

/-- Native transverse scaling preserves openness of the actual boundary chart image. -/
theorem isOpen_boundaryScaledRegion (a b : ℝ) : IsOpen (boundaryScaledRegion a b) :=
  boundaryScaleHomeomorph.isOpenMap _ (isOpen_boundaryModelRegion a b)

/-- Genuine native-scaled tangential and inward-height coordinates on the actual core boundary
source. -/
def coreBoundaryScaledHomeomorph (a b : ℝ) : CoreBoundaryTube a b ≃ₜ boundaryScaledRegion a b :=
  (coreBoundaryModelHomeomorph a b).trans (boundaryScaleHomeomorph.image (boundaryModelRegion a b))

/-- The scaled native boundary chart has the same original cutoff-minus-radius height. -/
theorem coreBoundaryScaledHomeomorph_height (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryScaledHomeomorph a b q).val.val.2 = 3 / 4 - originalMaxWeight
      (coreOriginalInclusion q.val) :=
  coreBoundaryModelHomeomorph_height a b q

/-- The scaled actual chart meets the model frontier exactly at the true native truncation boundary.
-/
theorem coreBoundaryScaledHomeomorph_frontier_iff (a b : ℝ) (q : CoreBoundaryTube a b) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (coreBoundaryScaledHomeomorph a b q).val ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q.val ∈ TruncationLocus := by
  rw [TauCeti.modelWithCornersHalfSpace_mem_frontier_range_iff]
  exact coreBoundaryHeightHomeomorph_zero_iff a b q

/-- The genuine inward-height scaling factor is the same original native transverse mass. -/
theorem coreBoundaryScale_factor (a b : ℝ) (q : CoreBoundaryTube a b) :
    1 + 4 * (coreBoundaryModelHomeomorph a b q).val.val.2 =
      4 * (1 - originalMaxWeight (coreOriginalInclusion q.val)) := by
  rw [coreBoundaryModelHomeomorph_height]
  ring

/-- The first genuine scaled tangential coordinate retains the original transverse mass. -/
theorem coreBoundaryScaledHomeomorph_first (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryScaledHomeomorph a b q).val.val.1.1 =
      4 * (1 - originalMaxWeight (coreOriginalInclusion q.val)) *
        (coreBoundaryModelHomeomorph a b q).val.val.1.1 := by
  change (1 + 4 * (coreBoundaryModelHomeomorph a b q).val.val.2) * _ = _
  rw [coreBoundaryScale_factor]
  rfl

/-- The second genuine scaled tangential coordinate retains the original transverse mass. -/
theorem coreBoundaryScaledHomeomorph_second (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryScaledHomeomorph a b q).val.val.1.2 =
      4 * (1 - originalMaxWeight (coreOriginalInclusion q.val)) *
        (coreBoundaryModelHomeomorph a b q).val.val.1.2 := by
  change (1 + 4 * (coreBoundaryModelHomeomorph a b q).val.val.2) * _ = _
  rw [coreBoundaryScale_factor]
  rfl

end TauCeti.FigureEight
