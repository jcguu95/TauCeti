/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCutoff

/-!
# The actual topological collar inside the compact core

The original-radius neighborhood of the actual truncation locus is the
half-open radial interval times the same native boundary link. The endpoint is
exactly the actual cutoff locus. No PL chart compatibility is asserted here.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual open original-radius collar neighborhood in the same native compact core. -/
def CoreCollarLocus : Set CompactCore := {q | 1 / 2 < originalMaxWeight (coreOriginalInclusion q)}

/-- The actual core collar neighborhood is open in the native compact quotient topology. -/
theorem isOpen_coreCollarLocus : IsOpen CoreCollarLocus :=
  isOpen_lt continuous_const (continuous_originalMaxWeight.comp continuous_coreOriginalInclusion)

/-- The actual core collar in the same original compact-cutoff topology. -/
def coreCollarCutoffHomeomorph : CoreCollarLocus ≃ₜ
    {q : OriginalCompactCutoff (3 / 4) // 1 / 2 < originalMaxWeight q.val.val} :=
  coreOriginalCutoffHomeomorph.subtype (fun _ => Iff.rfl)

/-- The same original compact cutoff and original open end define the actual core collar subspace.
-/
def cutoffConeHomeomorph :
    {q : OriginalCompactCutoff (3 / 4) // 1 / 2 < originalMaxWeight q.val.val} ≃ₜ
      {q : OriginalDeletedConeEnd // originalMaxWeight q.val.val ≤ 3 / 4} where
  toFun q := ⟨⟨q.val.val, (originalDeleted_mem_coneEnd_iff q.val.val).mpr q.property⟩,
    q.val.property⟩
  invFun q := ⟨⟨q.val.val, q.property⟩, (originalDeleted_mem_coneEnd_iff q.val.val).mp
    q.val.property⟩
  left_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk
    _

/-- The actual core collar has the original native cone radial coordinates below the common cutoff.
-/
def coreCollarCoordinatesHomeomorph : CoreCollarLocus ≃ₜ
    {p : VertexLevel × BoundaryLink // p.1.val ≤ 3 / 4} :=
  coreCollarCutoffHomeomorph.trans (cutoffConeHomeomorph.trans
    (originalDeletedConeEndHomeomorph.subtype (fun q => by
      rw [originalDeletedConeEndHomeomorph_level])))

/-- The actual core radial interval is half-open at its interior threshold and closed at the cutoff.
-/
def coreRadialProductHomeomorph :
    {p : VertexLevel × BoundaryLink // p.1.val ≤ 3 / 4} ≃ₜ Ioc (1 / 2 : ℝ) (3 / 4) × BoundaryLink
      where
  toFun p := (⟨p.val.1.val, ⟨p.val.1.property.1, p.property⟩⟩, p.val.2)
  invFun p := ⟨(⟨p.1.val, ⟨p.1.property.1, p.1.property.2.trans_lt (by norm_num)⟩⟩, p.2),
    p.1.property.2⟩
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

/-- The actual native compact-core collar is the original half-open radial interval times its native
boundary link. -/
def coreCollarHomeomorph : CoreCollarLocus ≃ₜ Ioc (1 / 2 : ℝ) (3 / 4) × BoundaryLink :=
  coreCollarCoordinatesHomeomorph.trans coreRadialProductHomeomorph

/-- The actual core collar retains the original native radial weight. -/
theorem coreCollarHomeomorph_level (q : CoreCollarLocus) :
    (coreCollarHomeomorph q).1.val = originalMaxWeight (coreOriginalInclusion q.val) :=
  originalDeletedConeEndHomeomorph_level (cutoffConeHomeomorph (coreCollarCutoffHomeomorph q)).val

/-- Every actual cutoff point belongs to the same native open collar neighborhood. -/
theorem TruncationLocus_subset_coreCollar : TruncationLocus ⊆ CoreCollarLocus := by
  intro q hq
  change 1 / 2 < originalMaxWeight (coreOriginalInclusion q)
  rw [(mem_TruncationLocus_iff_originalMaxWeight q).mp hq]
  norm_num

/-- The endpoint of the actual native core collar is exactly the actual truncation locus. -/
theorem coreCollar_endpoint_iff (q : CoreCollarLocus) :
    (coreCollarHomeomorph q).1.val = 3 / 4 ↔ q.val ∈ TruncationLocus := by
  rw [coreCollarHomeomorph_level]
  exact (mem_TruncationLocus_iff_originalMaxWeight q.val).symm

end TauCeti.FigureEight
