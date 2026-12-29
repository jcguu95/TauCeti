/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCollar
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusChartCover

/-!
# Actual native core boundary tubes

The original core collar and four actual link charts define genuine open
sources in the same compact core. The actual image subspace retains the native
core topology; no new product carrier replaces the compact quotient.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual boundary-link chart pullback in the original native core collar. -/
def CoreBoundaryChartSource (a b : ℝ) : Set CoreCollarLocus :=
  {q | (coreCollarHomeomorph q).2 ∈ BoundaryLinkChartSource a b}

/-- The actual selected native collar source is open in the collar. -/
theorem isOpen_coreBoundaryChartSource (a b : ℝ) : IsOpen (CoreBoundaryChartSource a b) :=
  (isOpen_boundaryLinkChartSource a b).preimage (continuous_snd.comp
    coreCollarHomeomorph.continuous)

/-- The actual native boundary tube is the selected collar's image in the same compact quotient. -/
def CoreBoundaryTube (a b : ℝ) : Set CompactCore :=
  Subtype.val '' CoreBoundaryChartSource a b

/-- Every actual native boundary tube is open in the same compact core. -/
theorem isOpen_coreBoundaryTube (a b : ℝ) : IsOpen (CoreBoundaryTube a b) :=
  isOpen_coreCollarLocus.isOpenMap_subtypeVal _ (isOpen_coreBoundaryChartSource a b)

/-- The actual selected collar inclusion into its native compact-core image. -/
def coreBoundaryTubeMap (a b : ℝ) (q : CoreBoundaryChartSource a b) : CoreBoundaryTube a b :=
  ⟨q.val.val, ⟨q.val, q.property, rfl⟩⟩

/-- The selected native collar inclusion has exactly its genuine core image as range. -/
theorem coreBoundaryTubeMap_bijective (a b : ℝ) : Function.Bijective (coreBoundaryTubeMap a b) := by
  constructor
  · intro x y h
    have hh : x.val.val = y.val.val := congrArg (fun q : CoreBoundaryTube a b => q.val) h
    exact Subtype.ext (Subtype.ext hh)
  · intro q
    obtain ⟨x, hx, he⟩ := q.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

/-- The actual selected native collar inclusion is continuous. -/
theorem continuous_coreBoundaryTubeMap (a b : ℝ) : Continuous (coreBoundaryTubeMap a b) :=
  (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The actual selected collar and its image carry the same native subspace topology. -/
def coreBoundaryTubeHomeomorph (a b : ℝ) : CoreBoundaryChartSource a b ≃ₜ CoreBoundaryTube a b where
  toEquiv := Equiv.ofBijective (coreBoundaryTubeMap a b) (coreBoundaryTubeMap_bijective a b)
  continuous_toFun := continuous_coreBoundaryTubeMap a b
  continuous_invFun := by
    let e := Equiv.ofBijective (coreBoundaryTubeMap a b) (coreBoundaryTubeMap_bijective a b)
    have hc : Continuous (fun q : CoreBoundaryTube a b => (e.symm q).val.val) := by
      have he (q : CoreBoundaryTube a b) : (e.symm q).val.val = q.val :=
        congrArg Subtype.val (e.apply_symm_apply q)
      convert (continuous_subtypeVal : Continuous (fun q : CoreBoundaryTube a b => q.val)) using 1
      funext q
      exact he q
    exact (hc.subtype_mk _).subtype_mk _

/-- The actual native boundary-tube image remains inside the original core collar. -/
theorem coreBoundaryTube_subset_collar (a b : ℝ) : CoreBoundaryTube a b ⊆ CoreCollarLocus := by
  rintro q ⟨x, _, rfl⟩
  exact x.property

/-- Every original core collar point is covered by an actual native boundary tube. -/
theorem coreCollar_boundaryTube_cover (q : CoreCollarLocus) :
    ∃ i j : Bool, q.val ∈ CoreBoundaryTube (torusHorizontalCut i) (torusVerticalCut j) := by
  obtain ⟨i, j, h⟩ := boundaryLinkLocalChart_cover (coreCollarHomeomorph q).2
  exact ⟨i, j, ⟨q, h, rfl⟩⟩

/-- Every genuine native truncation point belongs to an actual open boundary tube. -/
theorem truncation_boundaryTube_cover (q : CompactCore) (hq : q ∈ TruncationLocus) :
    ∃ i j : Bool, q ∈ CoreBoundaryTube (torusHorizontalCut i) (torusVerticalCut j) :=
  coreCollar_boundaryTube_cover ⟨q, TruncationLocus_subset_coreCollar hq⟩

end TauCeti.FigureEight
