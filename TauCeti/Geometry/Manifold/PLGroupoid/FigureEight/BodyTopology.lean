/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyStates

/-!
# Genuine simplex-interior open subspaces of the original quotient

Each positive native simplex stratum is saturated for the full original face
relation. Its image is open and has exactly the native simplex-interior topology,
with no point identifications added by the original quotient.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual image of one original simplex-interior stratum in the unchanged quotient. -/
def OriginalBody (b : Bool) : Set OriginalQuotient :=
  Set.range (fun x : originalBodyPieces b => Quotient.mk (Relation.EqvGen.setoid
    OriginalFaceIdentification) x.val)

/-- An original representative belongs to the body image exactly when it is in that native stratum.
-/
theorem originalQuotient_mk_mem_body_iff (b : Bool) (x : OriginalPieces) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ∈ OriginalBody b ↔ x ∈
      originalBodyPieces b := by
  constructor
  · rintro ⟨y, hy⟩
    have he := originalEqvGen_positive_eq (Quotient.exact hy) y.property.2
    rw [← he]
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Each actual original simplex-interior quotient image is open. -/
theorem isOpen_originalBody (b : Bool) : IsOpen (OriginalBody b) := by
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid
    OriginalFaceIdentification)) :=
    isQuotientMap_quotient_mk'
  have he : (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      OriginalBody b = originalBodyPieces b := by
    ext x
    exact originalQuotient_mk_mem_body_iff b x
  rw [← hq.isCoinducing.isOpen_preimage, he]
  exact isOpen_originalBodyPieces b

/-- The original native quotient projection onto one actual body image. -/
def originalBodyMap (b : Bool) (x : originalBodyPieces b) : OriginalBody b :=
  ⟨Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x.val, ⟨x, rfl⟩⟩

/-- The actual positive simplex stratum maps bijectively onto its unchanged original quotient image.
-/
theorem originalBodyMap_bijective (b : Bool) : Function.Bijective (originalBodyMap b) := by
  constructor
  · intro x y h
    exact Subtype.ext (originalEqvGen_positive_eq (Quotient.exact (congrArg Subtype.val h))
      x.property.2)
  · intro q
    obtain ⟨x, hx⟩ := q.property
    exact ⟨x, Subtype.ext hx⟩

/-- The actual original body projection is continuous in the native stratum topology. -/
theorem continuous_originalBodyMap (b : Bool) : Continuous (originalBodyMap b) :=
  (continuous_quot_mk.comp continuous_subtypeVal).subtype_mk _

/-- The full preimage of an actual body image is the same native simplex-interior stratum. -/
def originalBodyPreimageHomeomorph (b : Bool) :
    ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      OriginalBody b) ≃ₜ
      originalBodyPieces b := Homeomorph.setCongr (by
        ext x
        exact originalQuotient_mk_mem_body_iff b x)

/-- The actual original simplex-interior image has exactly the native positive-weight simplex
topology. -/
def originalBodyHomeomorph (b : Bool) : originalBodyPieces b ≃ₜ OriginalBody b where
  toEquiv := Equiv.ofBijective (originalBodyMap b) (originalBodyMap_bijective b)
  continuous_toFun := continuous_originalBodyMap b
  continuous_invFun := by
    let e := Equiv.ofBijective (originalBodyMap b) (originalBodyMap_bijective b)
    have hq : IsQuotientMap (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid
      OriginalFaceIdentification)) :=
      isQuotientMap_quotient_mk'
    apply (hq.restrictPreimage_isOpen (isOpen_originalBody b)).continuous_iff.mpr
    convert (originalBodyPreimageHomeomorph b).continuous using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (originalBodyPreimageHomeomorph b x)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rfl

end TauCeti.FigureEight
