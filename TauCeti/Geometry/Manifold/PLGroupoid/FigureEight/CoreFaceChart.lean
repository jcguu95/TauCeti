/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTubeHomeomorph

/-!
# Actual inherited-face plane charts in the native compact core

The same original core inclusion identifies each actual original face tube
strictly below the cutoff with an actual open core source. Its signed plane
chart retains the original face maps and all original barycentric coordinates.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Both actual native original face states retain the strict original compact-core cutoff. -/
theorem faceTwoState_mem_openCore (f : Fin 4) (b : Bool) (δ : ℝ) (z : faceBaseTube δ) :
    (faceStatePoint (faceTwoState f b) z.val).2 ∈ openCoreTetrahedron := by
  intro i
  obtain ⟨k, rfl⟩ := (faceTwoState f b).2.surjective i
  rw [faceStatePoint_weights]
  exact faceBaseTube_mem_openCore δ z k

/-- Every actual original face-tube point lies strictly below the same native core cutoff. -/
theorem originalFaceTube_radius_lt (f : Fin 4) (δ : ℝ) (q : OriginalFaceTube f δ) :
    originalMaxWeight q.val < 3 / 4 := by
  obtain ⟨⟨b, z⟩, hq⟩ := q.property
  rw [← hq]
  change maxWeight (faceStatePoint (faceTwoState f b) z.val).2 < 3 / 4
  exact maxWeight_lt _ _ (faceTwoState_mem_openCore f b δ z)

/-- The actual inherited-face tube source in the same native compact core. -/
def CoreFaceTube (f : Fin 4) (δ : ℝ) : Set CompactCore := coreOriginalInclusion ⁻¹' OriginalFaceTube
    f δ

/-- The actual native compact-core face-tube source is open. -/
theorem isOpen_coreFaceTube (f : Fin 4) (δ : ℝ) : IsOpen (CoreFaceTube f δ) :=
  (isOpen_originalFaceTube f δ).preimage continuous_coreOriginalInclusion

/-- The original core inclusion maps the actual core face-tube source to the same original face
tube. -/
def coreFaceTubeMap (f : Fin 4) (δ : ℝ) (q : CoreFaceTube f δ) : OriginalFaceTube f δ :=
  ⟨coreOriginalInclusion q.val, q.property⟩

/-- The actual native original inclusion is bijective on the two genuine face-tube sources. -/
theorem coreFaceTubeMap_bijective (f : Fin 4) (δ : ℝ) :
    Function.Bijective (coreFaceTubeMap f δ) := by
  constructor
  · intro x y h
    exact Subtype.ext (coreOriginalInclusion_injective (congrArg Subtype.val h))
  · intro q
    have hr : q.val ∈ Set.range coreOriginalInclusion := by
      rw [range_coreOriginalInclusion]
      exact (originalFaceTube_radius_lt f δ q).le
    obtain ⟨x, hx⟩ := hr
    exact ⟨⟨x, by change coreOriginalInclusion x ∈ OriginalFaceTube f δ; rw [hx]; exact q.property⟩,
      Subtype.ext hx⟩

/-- The actual native core-to-original face-tube comparison is continuous. -/
theorem continuous_coreFaceTubeMap (f : Fin 4) (δ : ℝ) : Continuous (coreFaceTubeMap f δ) :=
  (continuous_coreOriginalInclusion.comp continuous_subtypeVal).subtype_mk _

/-- The original native inclusion is a homeomorphism between the actual core and original face-tube
sources. -/
def coreFaceTubeHomeomorph (f : Fin 4) (δ : ℝ) :
    CoreFaceTube f δ ≃ₜ OriginalFaceTube f δ where
  toEquiv := Equiv.ofBijective (coreFaceTubeMap f δ) (coreFaceTubeMap_bijective f δ)
  continuous_toFun := continuous_coreFaceTubeMap f δ
  continuous_invFun := by
    let e := Equiv.ofBijective (coreFaceTubeMap f δ) (coreFaceTubeMap_bijective f δ)
    have hc : Continuous (fun q : OriginalFaceTube f δ => (e.symm q).val) := by
      apply isClosedEmbedding_coreOriginalInclusion.toIsEmbedding.continuous_iff.mpr
      have he (q : OriginalFaceTube f δ) : coreOriginalInclusion (e.symm q).val = q.val :=
        congrArg Subtype.val (e.apply_symm_apply q)
      convert (continuous_subtypeVal : Continuous (fun q : OriginalFaceTube f δ => q.val)) using 1
      funext q
      exact he q
    change Continuous (fun q => (⟨(e.symm q).val, (e.symm q).property⟩ : CoreFaceTube f δ))
    exact hc.subtype_mk _

/-- A genuine signed plane chart on the actual open native compact-core inherited-face tube. -/
def coreFacePlaneHomeomorph (f : Fin 4) (δ : ℝ) :
    CoreFaceTube f δ ≃ₜ faceTubePlaneRegion δ :=
  (coreFaceTubeHomeomorph f δ).trans (originalFaceTubePlaneHomeomorph f δ)

/-- Actual native core face-tube sources avoid the genuine truncation locus. -/
theorem coreFaceTube_not_mem_TruncationLocus (f : Fin 4) (δ : ℝ) (q : CoreFaceTube f δ) :
    q.val ∉ TruncationLocus :=
  (core_not_mem_TruncationLocus_iff_radius_lt q.val).mpr
    (originalFaceTube_radius_lt f δ (coreFaceTubeMap f δ q))

end TauCeti.FigureEight
