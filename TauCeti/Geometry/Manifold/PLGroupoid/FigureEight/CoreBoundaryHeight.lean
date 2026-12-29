/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBoundaryCoordinates

/-!
# Genuine zero-height coordinates at the native truncation boundary

The same original radial coordinate becomes cutoff minus radius. Its zero
locus is exactly the actual native truncation locus. The open rectangular
link chart is unchanged; native PL compatibility remains a separate proof.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual native radial interval measured inward from the original cutoff. -/
def coreRadialHeightHomeomorph : Ioc (1 / 2 : ℝ) (3 / 4) ≃ₜ Ico (0 : ℝ) (1 / 4) where
  toFun r := ⟨3 / 4 - r.val, ⟨by linarith [r.property.2], by linarith [r.property.1]⟩⟩
  invFun h := ⟨3 / 4 - h.val, ⟨by linarith [h.property.2], by linarith [h.property.1]⟩⟩
  left_inv r := by apply Subtype.ext; dsimp; ring
  right_inv h := by apply Subtype.ext; dsimp; ring
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _

/-- Actual inward height and rectangular coordinates on an open native core boundary tube. -/
def coreBoundaryHeightHomeomorph (a b : ℝ) :
    CoreBoundaryTube a b ≃ₜ Ico (0 : ℝ) (1 / 4) × (torusLocalChart a b).target :=
  (coreBoundaryRadialHomeomorph a b).trans
    (Homeomorph.prodCongr coreRadialHeightHomeomorph (Homeomorph.refl _))

/-- The actual native inward height is cutoff minus the same original maximum weight. -/
theorem coreBoundaryHeightHomeomorph_height (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryHeightHomeomorph a b q).1.val = 3 / 4 - originalMaxWeight (coreOriginalInclusion
      q.val) := by
  change 3 / 4 - (coreBoundaryRadialHomeomorph a b q).1.val = _
  rw [coreBoundaryRadialHomeomorph_level]

/-- Zero inward height is precisely the genuine native truncation boundary. -/
theorem coreBoundaryHeightHomeomorph_zero_iff (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryHeightHomeomorph a b q).1.val = 0 ↔ q.val ∈ TruncationLocus := by
  rw [coreBoundaryHeightHomeomorph_height, sub_eq_zero, eq_comm]
  exact (mem_TruncationLocus_iff_originalMaxWeight q.val).symm

end TauCeti.FigureEight
