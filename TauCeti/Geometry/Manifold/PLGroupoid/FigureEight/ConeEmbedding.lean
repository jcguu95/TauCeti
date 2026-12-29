/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeSaturation

/-!
# The actual open cone end in the original quotient

The native cone quotient embeds in the same untruncated prescribed-face
quotient, and its image has the actual open subspace topology.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Cone equivalence paths agree in the same original untruncated quotient. -/
theorem conePiecesOriginal_sound {x y : ConePieces}
    (h : Relation.EqvGen ConeFaceIdentification x y) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (conePiecesOriginal x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (conePiecesOriginal y) := by
  induction h with
  | rel x y h => exact Quotient.sound (Relation.EqvGen.rel _ _ (coneFaceIdentification_original h))
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- Inclusion of the actual cone quotient in the same original untruncated face quotient. -/
def coneQuotientInclusion : ConeQuotient → OriginalQuotient :=
  Quotient.lift (fun x => Quotient.mk _ (conePiecesOriginal x))
    (fun _ _ h => conePiecesOriginal_sound h)

/-- Inclusion of the actual original cone quotient is continuous. -/
theorem continuous_coneQuotientInclusion : Continuous coneQuotientInclusion :=
  (continuous_quot_mk.comp continuous_conePiecesOriginal).quotient_lift _

/-- No extra identifications are introduced by inclusion of the actual original cone quotient. -/
theorem coneQuotientInclusion_injective : Function.Injective coneQuotientInclusion := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (originalEqvGen_restrict_cones (Quotient.exact h)
        x.2.1 y.2.1 x.2.2.property y.2.2.property)

/-- The actual deleted-vertex cone end in the same original untruncated quotient. -/
def OriginalConeEnd : Set OriginalQuotient :=
  {q | ∃ x : OriginalPieces, Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x = q ∧
    inVertexCone x}

/-- The actual native cone quotient has precisely the original cone end as its image. -/
theorem range_coneQuotientInclusion : Set.range coneQuotientInclusion = OriginalConeEnd := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x => exact ⟨conePiecesOriginal x, rfl, x.2.1, x.2.2.property⟩
  · rintro ⟨x, hx, i, hi⟩
    exact ⟨Quotient.mk _ (coneRepresentative x i hi), hx⟩

/-- Original cone-end membership is detected on every original native representative. -/
theorem originalQuotient_mk_mem_coneEnd_iff (x : OriginalPieces) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ∈ OriginalConeEnd ↔
      inVertexCone x := by
  constructor
  · rintro ⟨y, hy, hi⟩
    exact (originalEqvGen_inVertexCone (Quotient.exact hy)).mp hi
  · intro hi
    exact ⟨x, rfl, hi⟩

/-- The original native cone-piece range is exactly the preimage of the actual open cone end. -/
theorem range_conePiecesOriginal : Set.range conePiecesOriginal =
    (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      OriginalConeEnd := by
  ext x
  change x ∈ Set.range conePiecesOriginal ↔
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ∈ OriginalConeEnd
  rw [originalQuotient_mk_mem_coneEnd_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.2.1, y.2.2.property⟩
  · rintro ⟨i, hi⟩
    exact ⟨coneRepresentative x i hi, rfl⟩

/-- The actual original cone end is open in the same original face-quotient topology. -/
theorem isOpen_originalConeEnd : IsOpen OriginalConeEnd := by
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
      (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage, ← range_conePiecesOriginal]
  exact isOpenMap_conePiecesOriginal.isOpen_range

/-- The actual native cone pieces are homeomorphic to the original quotient preimage of its cone end. -/
def originalConePreimageHomeomorph :
    ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      OriginalConeEnd) ≃ₜ ConePieces :=
  ((isOpenEmbedding_conePiecesOriginal.toIsEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr range_conePiecesOriginal)).symm

/-- The cone quotient map with the actual original open cone-end target. -/
def coneQuotientMap (x : ConeQuotient) : OriginalConeEnd :=
  ⟨coneQuotientInclusion x, by
    have h : coneQuotientInclusion x ∈ Set.range coneQuotientInclusion := ⟨x, rfl⟩
    rwa [range_coneQuotientInclusion] at h⟩

/-- The actual cone quotient map is bijective onto the original open cone end. -/
theorem coneQuotientMap_bijective : Function.Bijective coneQuotientMap := by
  constructor
  · intro x y h
    exact coneQuotientInclusion_injective (congrArg Subtype.val h)
  · intro q
    have h : q.val ∈ Set.range coneQuotientInclusion := by
      rw [range_coneQuotientInclusion]
      exact q.property
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩

/-- The actual cone quotient map to the original cone-end subspace is continuous. -/
theorem continuous_coneQuotientMap : Continuous coneQuotientMap :=
  continuous_coneQuotientInclusion.subtype_mk _

/-- The original open cone end carries exactly the native vertex-cone face-quotient topology. -/
def originalConeQuotientHomeomorph : ConeQuotient ≃ₜ OriginalConeEnd where
  toEquiv := Equiv.ofBijective coneQuotientMap coneQuotientMap_bijective
  continuous_toFun := continuous_coneQuotientMap
  continuous_invFun := by
    let e := Equiv.ofBijective coneQuotientMap coneQuotientMap_bijective
    have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
        (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
    have hr := hq.restrictPreimage_isOpen isOpen_originalConeEnd
    apply hr.continuous_iff.mpr
    have hc : Continuous (fun x => Quotient.mk (Relation.EqvGen.setoid ConeFaceIdentification)
        (originalConePreimageHomeomorph x)) :=
      continuous_quot_mk.comp originalConePreimageHomeomorph.continuous
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ (originalConePreimageHomeomorph x))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    have he : conePiecesOriginal (originalConePreimageHomeomorph x) = x.val :=
      congrArg Subtype.val (originalConePreimageHomeomorph.symm_apply_apply x)
    change Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x.val =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
        (conePiecesOriginal (originalConePreimageHomeomorph x))
    exact congrArg (Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)) he.symm

/-- The actual original deleted-vertex cone end is the radial interval times the native boundary link. -/
def originalConeEndHomeomorph : OriginalConeEnd ≃ₜ VertexLevel × BoundaryLink :=
  originalConeQuotientHomeomorph.symm.trans coneQuotientHomeomorph

end TauCeti.FigureEight
