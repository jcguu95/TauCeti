/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Boundary

/-!
# The quotient of the eight actual truncation triangles

The sides inherit the original prescribed affine face identifications. The
inclusion descends to the same compact core, retaining the geometric carrier.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The eight actual triangular pieces of the truncation boundary. -/
abbrev BoundaryPieces := Bool × (Σ i : Fin 4, truncationFace i)

/-- Inclusion of an actual triangular piece in its compact tetrahedron. -/
def boundaryPiecesInclusion (x : BoundaryPieces) : Pieces :=
  (x.1, truncationFaceInclusion x.2.1 x.2.2)

/-- The boundary sides are glued by the same prescribed affine face maps. -/
inductive BoundaryFaceIdentification : BoundaryPieces → BoundaryPieces → Prop
  | glue (f i : Fin 4) (x : truncationFace i) (y : truncationFace (facePerm f i))
      (onFace : x.val.weights f = 0)
      (coordinates : ∀ j, y.val.weights (facePerm f j) = x.val.weights j) :
      BoundaryFaceIdentification (false, ⟨i, x⟩) (true, ⟨facePerm f i, y⟩)

/-- The boundary link uses the actual eight triangles and their inherited side maps. -/
abbrev BoundaryLink := Quotient (Relation.EqvGen.setoid BoundaryFaceIdentification)

/-- Every generating boundary side gluing is one of the compact core's face gluings. -/
theorem boundaryFaceIdentification_inclusion {x y : BoundaryPieces}
    (h : BoundaryFaceIdentification x y) :
    FaceIdentification (boundaryPiecesInclusion x) (boundaryPiecesInclusion y) := by
  cases h with
  | glue f i x y onFace coordinates =>
    exact FaceIdentification.glue f (truncationFaceInclusion i x)
      (truncationFaceInclusion (facePerm f i) y) onFace coordinates

/-- Boundary side equivalence respects the compact core's actual quotient map. -/
theorem boundaryPiecesInclusion_sound {x y : BoundaryPieces}
    (h : Relation.EqvGen BoundaryFaceIdentification x y) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (boundaryPiecesInclusion x) =
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (boundaryPiecesInclusion y) := by
  induction h with
  | rel x y h =>
    exact Quotient.sound (Relation.EqvGen.rel _ _ (boundaryFaceIdentification_inclusion h))
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- The map from the actual triangle-side quotient to the prescribed compact core. -/
def boundaryLinkInclusion : BoundaryLink → CompactCore :=
  Quotient.lift (fun x => Quotient.mk _ (boundaryPiecesInclusion x))
    (fun _ _ h => boundaryPiecesInclusion_sound h)

/-- On each of the eight native pieces, the boundary inclusion is the original core quotient. -/
@[simp] theorem boundaryLinkInclusion_mk (x : BoundaryPieces) :
    boundaryLinkInclusion (Quotient.mk _ x) =
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (boundaryPiecesInclusion x) := rfl

/-- The native eight-piece inclusion is continuous before passing to the quotient. -/
theorem continuous_boundaryPiecesInclusion : Continuous boundaryPiecesInclusion := by
  apply continuous_fst.prodMk
  have h : Continuous (fun x : (Σ i : Fin 4, truncationFace i) =>
      truncationFaceInclusion x.1 x.2) :=
    continuous_sigma fun i => continuous_truncationFaceInclusion i
  exact h.comp continuous_snd

/-- The actual boundary quotient map into the same compact core is continuous. -/
theorem continuous_boundaryLinkInclusion : Continuous boundaryLinkInclusion :=
  (continuous_quot_mk.comp continuous_boundaryPiecesInclusion).quotient_lift _

/-- Each of the native truncation faces is compact. -/
instance (i : Fin 4) : CompactSpace (truncationFace i) :=
  (boundaryTriangleHomeomorph i).compactSpace

/-- The eight-triangle side quotient is compact in its native quotient topology. -/
instance : CompactSpace BoundaryLink := inferInstance

end TauCeti.FigureEight
