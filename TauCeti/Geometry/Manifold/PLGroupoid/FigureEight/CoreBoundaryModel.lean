/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBoundaryHeight
public import TauCeti.Geometry.Manifold.Instances.HalfSpace

/-!
# Actual half-space charts at the native compact-core boundary

The existing product half-space model has a two-dimensional tangential factor.
The genuine inward-height charts take values in open subsets of this same
model, and the model frontier is exactly the actual native truncation locus.
Piecewise affine compatibility is still a separate obligation.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The existing real two-dimensional product half-space, with actual normal height. -/
abbrev NativeHalfSpace := {q : (ℝ × ℝ) × ℝ | 0 ≤ q.2}

/-- The actual boundary chart's open rectangular image in the existing half-space model. -/
def boundaryModelRegion (a b : ℝ) : Set NativeHalfSpace :=
  {q | q.val.2 < 1 / 4 ∧ q.val.1 ∈ (torusLocalChart a b).target}

/-- The actual boundary coordinate image is open in the existing half-space topology. -/
theorem isOpen_boundaryModelRegion (a b : ℝ) : IsOpen (boundaryModelRegion a b) :=
  (isOpen_lt (continuous_snd.comp continuous_subtypeVal) continuous_const).inter
    ((torusLocalChart a b).open_target.preimage (continuous_fst.comp continuous_subtypeVal))

/-- Genuine height and rectangle coordinates are homeomorphic to the actual open model image. -/
def boundaryHeightModelHomeomorph (a b : ℝ) :
    Ico (0 : ℝ) (1 / 4) × (torusLocalChart a b).target ≃ₜ boundaryModelRegion a b where
  toFun p := ⟨⟨(p.2.val, p.1.val), p.1.property.1⟩, ⟨p.1.property.2, p.2.property⟩⟩
  invFun q := (⟨q.val.val.2, ⟨q.val.property, q.property.1⟩⟩, ⟨q.val.val.1, q.property.2⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (((continuous_subtypeVal.comp continuous_snd).prodMk
    (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).prodMk
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)

/-- A genuine open half-space chart on the same native compact-core boundary tube. -/
def coreBoundaryModelHomeomorph (a b : ℝ) : CoreBoundaryTube a b ≃ₜ boundaryModelRegion a b :=
  (coreBoundaryHeightHomeomorph a b).trans (boundaryHeightModelHomeomorph a b)

/-- The actual model coordinate retains cutoff minus the original native radius. -/
theorem coreBoundaryModelHomeomorph_height (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryModelHomeomorph a b q).val.val.2 = 3 / 4 - originalMaxWeight (coreOriginalInclusion
      q.val) :=
  coreBoundaryHeightHomeomorph_height a b q

/-- The model frontier of the actual native boundary chart is exactly the genuine truncation locus.
-/
theorem coreBoundaryModelHomeomorph_frontier_iff (a b : ℝ) (q : CoreBoundaryTube a b) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (coreBoundaryModelHomeomorph a b q).val ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q.val ∈ TruncationLocus := by
  rw [TauCeti.modelWithCornersHalfSpace_mem_frontier_range_iff]
  exact coreBoundaryHeightHomeomorph_zero_iff a b q

end TauCeti.FigureEight
