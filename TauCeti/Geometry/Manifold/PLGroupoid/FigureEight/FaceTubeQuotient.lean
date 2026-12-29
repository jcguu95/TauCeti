/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTubeOpen

/-!
# The actual open face-tube image in the original quotient

The original face-quotient kernel restricted to the actual two native tubes has
exactly the topology of its open image in the same original quotient. Plane
coordinate identification and PL chart compatibility remain separate steps.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual original face-quotient kernel on the two native face tubes. -/
def faceTubeSetoid (f : Fin 4) (δ : ℝ) : Setoid (FaceTubePieces δ) :=
  Setoid.ker (fun x => Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
    (faceTubePiecesOriginal f δ x))

/-- The native tube kernel retains precisely the full original face-equivalence relation. -/
theorem faceTubeSetoid_iff (f : Fin 4) (δ : ℝ) (x y : FaceTubePieces δ) :
    faceTubeSetoid f δ x y ↔ Relation.EqvGen OriginalFaceIdentification
      (faceTubePiecesOriginal f δ x) (faceTubePiecesOriginal f δ y) := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- The quotient of the actual native tubes by the unchanged original face-equivalence kernel. -/
abbrev FaceTubeQuotient (f : Fin 4) (δ : ℝ) := Quotient (faceTubeSetoid f δ)

/-- The actual face-tube image in the same original two-simplex face quotient. -/
def OriginalFaceTube (f : Fin 4) (δ : ℝ) : Set OriginalQuotient :=
  Set.range (fun x : FaceTubePieces δ => Quotient.mk
    (Relation.EqvGen.setoid OriginalFaceIdentification) (faceTubePiecesOriginal f δ x))

/-- Every original representative detects membership in the actual saturated face-tube image. -/
theorem originalQuotient_mk_mem_faceTube_iff (f : Fin 4) (δ : ℝ)
    (x : OriginalPieces) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ∈ OriginalFaceTube f δ ↔
      x ∈ Set.range (faceTubePiecesOriginal f δ) := by
  constructor
  · rintro ⟨y, hy⟩
    exact (originalEqvGen_faceTube_range f δ (Quotient.exact hy)).mp ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- The original quotient preimage of its actual tube image is exactly the native open tube range. -/
theorem range_faceTubePiecesOriginal (f : Fin 4) (δ : ℝ) :
    Set.range (faceTubePiecesOriginal f δ) =
      (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
        OriginalFaceTube f δ := by
  ext x
  exact (originalQuotient_mk_mem_faceTube_iff f δ x).symm

/-- The actual native face-tube image is open in the original quotient topology. -/
theorem isOpen_originalFaceTube (f : Fin 4) (δ : ℝ) :
    IsOpen (OriginalFaceTube f δ) := by
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
      (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage, ← range_faceTubePiecesOriginal f δ]
  exact (isOpenMap_faceTubePiecesOriginal f δ).isOpen_range

/-- Native tube pieces have the original quotient preimage's actual open subspace topology. -/
def faceTubePreimageHomeomorph (f : Fin 4) (δ : ℝ) :
    FaceTubePieces δ ≃ₜ
      ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
        OriginalFaceTube f δ) :=
  (isOpenEmbedding_faceTubePiecesOriginal f δ).toIsEmbedding.toHomeomorph |>.trans
    (Homeomorph.setCongr (range_faceTubePiecesOriginal f δ))

/-- The original quotient projection of the actual native tube pieces onto their open image. -/
def faceTubePieceProjection (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    OriginalFaceTube f δ :=
  ⟨Quotient.mk _ (faceTubePiecesOriginal f δ x), ⟨x, rfl⟩⟩

/-- The actual native tube projection has the original open image's quotient topology. -/
theorem isQuotientMap_faceTubePieceProjection (f : Fin 4) (δ : ℝ) :
    IsQuotientMap (faceTubePieceProjection f δ) := by
  let q := @Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hr := hq.restrictPreimage_isOpen (isOpen_originalFaceTube f δ)
  have hp := hr.comp (faceTubePreimageHomeomorph f δ).isQuotientMap
  convert hp using 1
  funext x
  apply Subtype.ext
  rfl

/-- The native original-kernel quotient maps to its actual open original image. -/
def faceTubeQuotientMap (f : Fin 4) (δ : ℝ) :
    FaceTubeQuotient f δ → OriginalFaceTube f δ :=
  Quotient.lift (faceTubePieceProjection f δ) (fun _ _ h => Subtype.ext h)

/-- The native original-kernel quotient maps bijectively onto the actual original tube image. -/
theorem faceTubeQuotientMap_bijective (f : Fin 4) (δ : ℝ) :
    Function.Bijective (faceTubeQuotientMap f δ) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
  · rintro ⟨q, x, hx⟩
    exact ⟨Quotient.mk _ x, Subtype.ext hx⟩

/-- The unchanged original-kernel tube quotient has its actual open original subspace topology. -/
def originalFaceTubeHomeomorph (f : Fin 4) (δ : ℝ) :
    FaceTubeQuotient f δ ≃ₜ OriginalFaceTube f δ where
  toEquiv := Equiv.ofBijective (faceTubeQuotientMap f δ) (faceTubeQuotientMap_bijective f δ)
  continuous_toFun := (isQuotientMap_faceTubePieceProjection f δ).continuous.quotient_lift _
  continuous_invFun := by
    let e := Equiv.ofBijective (faceTubeQuotientMap f δ) (faceTubeQuotientMap_bijective f δ)
    apply (isQuotientMap_faceTubePieceProjection f δ).continuous_iff.mpr
    have hc : Continuous (fun x : FaceTubePieces δ => Quotient.mk (faceTubeSetoid f δ) x) :=
      continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

end TauCeti.FigureEight
