/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeOpen

/-!
# The actual open edge-tube image in the original quotient

The original face-quotient kernel restricted to the actual six native tubes has
exactly the topology of its open image in the same original quotient. Plane
coordinate identification and PL chart compatibility remain separate steps.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual original face-quotient kernel on the six native edge tubes. -/
def edgeTubeSetoid (c : Fin 2) (δ l r : ℝ) : Setoid (EdgeTubePieces δ l r) :=
  Setoid.ker (fun x => Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
    (edgeTubePiecesOriginal c δ l r x))

/-- The native tube kernel retains precisely the full original face-equivalence relation. -/
theorem edgeTubeSetoid_iff (c : Fin 2) (δ l r : ℝ) (x y : EdgeTubePieces δ l r) :
    edgeTubeSetoid c δ l r x y ↔ Relation.EqvGen OriginalFaceIdentification
      (edgeTubePiecesOriginal c δ l r x) (edgeTubePiecesOriginal c δ l r y) := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- The quotient of the actual native tubes by the unchanged original face-equivalence kernel. -/
abbrev EdgeTubeQuotient (c : Fin 2) (δ l r : ℝ) := Quotient (edgeTubeSetoid c δ l r)

/-- The actual edge-tube image in the same original two-simplex face quotient. -/
def OriginalEdgeTube (c : Fin 2) (δ l r : ℝ) : Set OriginalQuotient :=
  Set.range (fun x : EdgeTubePieces δ l r => Quotient.mk
    (Relation.EqvGen.setoid OriginalFaceIdentification) (edgeTubePiecesOriginal c δ l r x))

/-- Every original representative detects membership in the actual saturated edge-tube image. -/
theorem originalQuotient_mk_mem_edgeTube_iff (c : Fin 2) (δ l r : ℝ)
    (x : OriginalPieces) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ∈ OriginalEdgeTube c δ l r ↔
      x ∈ Set.range (edgeTubePiecesOriginal c δ l r) := by
  constructor
  · rintro ⟨y, hy⟩
    exact (originalEqvGen_edgeTube_range c δ l r (Quotient.exact hy)).mp ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- The original quotient preimage of its actual tube image is exactly the native open tube range. -/
theorem range_edgeTubePiecesOriginal (c : Fin 2) (δ l r : ℝ) :
    Set.range (edgeTubePiecesOriginal c δ l r) =
      (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
        OriginalEdgeTube c δ l r := by
  ext x
  exact (originalQuotient_mk_mem_edgeTube_iff c δ l r x).symm

/-- The actual native edge-tube image is open in the original quotient topology. -/
theorem isOpen_originalEdgeTube (c : Fin 2) (δ l r : ℝ) :
    IsOpen (OriginalEdgeTube c δ l r) := by
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
      (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage, ← range_edgeTubePiecesOriginal c δ l r]
  exact (isOpenMap_edgeTubePiecesOriginal c δ l r).isOpen_range

/-- Native tube pieces have the original quotient preimage's actual open subspace topology. -/
def edgeTubePreimageHomeomorph (c : Fin 2) (δ l r : ℝ) :
    EdgeTubePieces δ l r ≃ₜ
      ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
        OriginalEdgeTube c δ l r) :=
  (isOpenEmbedding_edgeTubePiecesOriginal c δ l r).toIsEmbedding.toHomeomorph |>.trans
    (Homeomorph.setCongr (range_edgeTubePiecesOriginal c δ l r))

/-- The original quotient projection of the actual native tube pieces onto their open image. -/
def edgeTubePieceProjection (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) :
    OriginalEdgeTube c δ l r :=
  ⟨Quotient.mk _ (edgeTubePiecesOriginal c δ l r x), ⟨x, rfl⟩⟩

/-- The actual native tube projection has the original open image's quotient topology. -/
theorem isQuotientMap_edgeTubePieceProjection (c : Fin 2) (δ l r : ℝ) :
    IsQuotientMap (edgeTubePieceProjection c δ l r) := by
  let q := @Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hr := hq.restrictPreimage_isOpen (isOpen_originalEdgeTube c δ l r)
  have hp := hr.comp (edgeTubePreimageHomeomorph c δ l r).isQuotientMap
  convert hp using 1
  funext x
  apply Subtype.ext
  rfl

/-- The native original-kernel quotient maps to its actual open original image. -/
def edgeTubeQuotientMap (c : Fin 2) (δ l r : ℝ) :
    EdgeTubeQuotient c δ l r → OriginalEdgeTube c δ l r :=
  Quotient.lift (edgeTubePieceProjection c δ l r) (fun _ _ h => Subtype.ext h)

/-- The native original-kernel quotient maps bijectively onto the actual original tube image. -/
theorem edgeTubeQuotientMap_bijective (c : Fin 2) (δ l r : ℝ) :
    Function.Bijective (edgeTubeQuotientMap c δ l r) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h _ =>
      induction y using Quotient.inductionOn with
      | h _ =>
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
  · rintro ⟨q, x, hx⟩
    exact ⟨Quotient.mk _ x, Subtype.ext hx⟩

/-- The unchanged original-kernel tube quotient has its actual open original subspace topology. -/
def originalEdgeTubeHomeomorph (c : Fin 2) (δ l r : ℝ) :
    EdgeTubeQuotient c δ l r ≃ₜ OriginalEdgeTube c δ l r where
  toEquiv := Equiv.ofBijective (edgeTubeQuotientMap c δ l r) (edgeTubeQuotientMap_bijective c δ l r)
  continuous_toFun := (isQuotientMap_edgeTubePieceProjection c δ l r).continuous.quotient_lift _
  continuous_invFun := by
    let e := Equiv.ofBijective (edgeTubeQuotientMap c δ l r) (edgeTubeQuotientMap_bijective c δ l r)
    apply (isQuotientMap_edgeTubePieceProjection c δ l r).continuous_iff.mpr
    have hc : Continuous (fun x : EdgeTubePieces δ l r => Quotient.mk (edgeTubeSetoid c δ l r) x) :=
      continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

end TauCeti.FigureEight
