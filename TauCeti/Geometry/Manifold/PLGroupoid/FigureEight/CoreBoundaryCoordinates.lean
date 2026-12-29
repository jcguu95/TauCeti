/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBoundaryTube

/-!
# Genuine local radial coordinates on actual native boundary tubes

The original native collar and link charts identify each actual open core
boundary source with its original half-open interval and open rectangle. The
radial endpoint remains exactly the genuine native truncation locus.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual boundary-tube source in original radial and native link coordinates. -/
def coreBoundaryCollarHomeomorph (a b : ℝ) : CoreBoundaryTube a b ≃ₜ
    {p : Ioc (1 / 2 : ℝ) (3 / 4) × BoundaryLink // p.2 ∈ BoundaryLinkChartSource a b} :=
  (coreBoundaryTubeHomeomorph a b).symm.trans (coreCollarHomeomorph.subtype (fun _ => Iff.rfl))

/-- Separate the actual selected link chart from the unchanged native radial coordinate. -/
def coreBoundaryLinkProductHomeomorph (a b : ℝ) :
    {p : Ioc (1 / 2 : ℝ) (3 / 4) × BoundaryLink // p.2 ∈ BoundaryLinkChartSource a b} ≃ₜ
      Ioc (1 / 2 : ℝ) (3 / 4) × BoundaryLinkChartSource a b where
  toFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtypeVal.comp
    continuous_snd)).subtype_mk _

/-- Genuine radial and rectangular chart coordinates on an actual open native core boundary source.
-/
def coreBoundaryRadialHomeomorph (a b : ℝ) :
    CoreBoundaryTube a b ≃ₜ Ioc (1 / 2 : ℝ) (3 / 4) × (torusLocalChart a b).target :=
  ((coreBoundaryCollarHomeomorph a b).trans (coreBoundaryLinkProductHomeomorph a b)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (boundaryLinkLocalHomeomorph a b))

/-- The native boundary-tube radial coordinate is the same original maximum vertex weight. -/
theorem coreBoundaryRadialHomeomorph_level (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryRadialHomeomorph a b q).1.val = originalMaxWeight (coreOriginalInclusion q.val) :=
      by
  let x := (coreBoundaryTubeHomeomorph a b).symm q
  have hx : x.val.val = q.val := congrArg Subtype.val ((coreBoundaryTubeHomeomorph a
    b).apply_symm_apply q)
  change (coreCollarHomeomorph x.val).1.val = originalMaxWeight (coreOriginalInclusion q.val)
  rw [coreCollarHomeomorph_level, hx]

/-- The actual native boundary chart radial endpoint is precisely the actual truncation locus. -/
theorem coreBoundaryRadialHomeomorph_endpoint_iff (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryRadialHomeomorph a b q).1.val = 3 / 4 ↔ q.val ∈ TruncationLocus := by
  rw [coreBoundaryRadialHomeomorph_level]
  exact (mem_TruncationLocus_iff_originalMaxWeight q.val).symm

end TauCeti.FigureEight
