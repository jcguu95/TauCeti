/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CompactCutoffs
public import Mathlib.Topology.Connected.Basic

/-!
# Connected native collars outside every compact radius cutoff

Each cutoff complement in the same original deleted quotient is the actual
native radial interval times its boundary torus. These connected complements
are cofinal outside compact subsets, giving the single-end criterion.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual original end beyond a native compact radial cutoff. -/
def OriginalHighEnd (c : ℝ) : Set OriginalDeletedQuotient :=
  {q | c < originalMaxWeight q.val}

/-- The actual high end is precisely the complement of its native compact radius cutoff. -/
theorem originalHighEnd_eq_compl (c : ℝ) : OriginalHighEnd c = (OriginalCompactCutoff c)ᶜ := by
  ext q
  change c < originalMaxWeight q.val ↔ ¬ originalMaxWeight q.val ≤ c
  exact not_le.symm

/-- High-end points lie in the actual original open cone end, in its unchanged native topology. -/
def highEndConeHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ
    {q : OriginalDeletedConeEnd // c < originalMaxWeight q.val.val} where
  toFun q := ⟨⟨q.val, (originalDeleted_mem_coneEnd_iff q.val).mpr (hc.trans q.property)⟩,
    q.property⟩
  invFun q := ⟨q.val.val, q.property⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The high end in actual native cone coordinates uses the same original radial cutoff. -/
def highEndCoordinatesHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ
    {p : VertexLevel × BoundaryLink // c < p.1.val} :=
  (highEndConeHomeomorph c hc).trans (originalDeletedConeEndHomeomorph.subtype (fun q => by
    rw [originalDeletedConeEndHomeomorph_level]))

/-- The native high radial interval is the actual interval above the same cutoff. -/
def highRadialProductHomeomorph (c : ℝ) (hc : 1 / 2 < c) :
    {p : VertexLevel × BoundaryLink // c < p.1.val} ≃ₜ Ioo c 1 × BoundaryLink where
  toFun p := (⟨p.val.1.val, ⟨p.property, p.val.1.property.2⟩⟩, p.val.2)
  invFun p := ⟨(⟨p.1.val, ⟨hc.trans p.1.property.1, p.1.property.2⟩⟩, p.2), p.1.property.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun :=
    (((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _

/-- The actual complement of every native compact cutoff is its radial interval times the original
boundary link. -/
def originalHighEndHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ Ioo c 1 × BoundaryLink
    :=
  (highEndCoordinatesHomeomorph c hc).trans (highRadialProductHomeomorph c hc)

/-- The actual native boundary link is connected by its original eight-triangle torus homeomorphism.
-/
instance : ConnectedSpace BoundaryLink := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  exact boundaryLinkTorusHomeomorph.symm.surjective.connectedSpace
    boundaryLinkTorusHomeomorph.symm.continuous

/-- Every actual high end below the deleted ideal vertex is connected. -/
theorem isConnected_originalHighEnd (c : ℝ) (hc0 : 1 / 2 < c) (hc1 : c < 1) :
    IsConnected (OriginalHighEnd c) := by
  let : ConnectedSpace (Ioo c (1 : ℝ)) := Subtype.connectedSpace
    ⟨Set.nonempty_Ioo.mpr hc1, isPreconnected_Ioo⟩
  let : ConnectedSpace (OriginalHighEnd c) := (originalHighEndHomeomorph c
    hc0).symm.surjective.connectedSpace
    (originalHighEndHomeomorph c hc0).symm.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

/-- Every actual compact subset lies inside a native compact cutoff with a connected actual collar
complement. -/
theorem original_single_end_cutoff_criterion (K : Set OriginalDeletedQuotient) (hK : IsCompact K) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧ K ⊆ OriginalCompactCutoff c ∧
      IsCompact (OriginalCompactCutoff c) ∧ IsConnected (OriginalCompactCutoff c)ᶜ := by
  obtain ⟨c, hc0, hc1, hsub⟩ := originalCompactCutoff_cofinal K hK
  refine ⟨c, hc0, hc1, hsub, isCompact_originalCompactCutoff c hc1, ?_⟩
  rw [← originalHighEnd_eq_compl]
  exact isConnected_originalHighEnd c hc0 hc1

end TauCeti.FigureEight
