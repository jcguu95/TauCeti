/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeIdentification
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# The actual original vertex-cone quotient

Native cone coordinates retain precisely the prescribed boundary-side gluing,
in both directions, and therefore identify the actual cone quotient topology.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The quotient of the actual original vertex cones by the prescribed affine face maps. -/
abbrev ConeQuotient := Quotient (Relation.EqvGen.setoid ConeFaceIdentification)

/-- Inverse native radial coordinates realize the actual original cone point. -/
@[simp] theorem conePiecesHomeomorph_symm_apply (t : VertexLevel) (b : Bool)
    (i : Fin 4) (x : truncationFace i) :
    conePiecesHomeomorph.symm (t, (b, ⟨i, x⟩)) =
      (b, ⟨i, vertexConeHomeomorph i (t, boundaryTriangleInverse i x)⟩) := rfl

/-- Every prescribed cutoff-side gluing at an original radial level is an actual cone-side gluing. -/
theorem collarFaceIdentification_native_inverse {x y : CollarPieces}
    (h : CollarFaceIdentification x y) :
    ConeFaceIdentification (conePiecesHomeomorph.symm x) (conePiecesHomeomorph.symm y) := by
  cases h with
  | glue t x y h =>
    cases h with
    | glue f i x y onFace coordinates =>
      rw [conePiecesHomeomorph_symm_apply, conePiecesHomeomorph_symm_apply]
      apply ConeFaceIdentification.glue f i
      · have hfi : f ≠ i := by
          intro heq
          subst f
          have hp : x.val.weights i = 3 / 4 := x.property
          rw [onFace] at hp
          norm_num at hp
        change (vertexConeMap i t (boundaryTriangleInverse i x)).weights f = 0
        rw [vertexConeMap_other i t _ f hfi, boundaryTriangleInverse_weights, onFace]
        simp
      · intro j
        change (vertexConeMap (facePerm f i) t (boundaryTriangleInverse (facePerm f i) y)).weights
            (facePerm f j) = (vertexConeMap i t (boundaryTriangleInverse i x)).weights j
        by_cases hji : j = i
        · subst j
          rw [vertexConeMap_vertex, vertexConeMap_vertex]
        · have hp : facePerm f j ≠ facePerm f i := fun heq => hji ((facePerm f).injective heq)
          rw [vertexConeMap_other _ _ _ _ hp, vertexConeMap_other _ _ _ _ hji,
            boundaryTriangleInverse_weights, boundaryTriangleInverse_weights, coordinates j]

/-- Native cone coordinates retain exactly each prescribed original face generator. -/
theorem conePiecesHomeomorph_face_iff (x y : ConePieces) :
    ConeFaceIdentification x y ↔
      CollarFaceIdentification (conePiecesHomeomorph x) (conePiecesHomeomorph y) := by
  constructor
  · exact coneFaceIdentification_coordinates
  · intro h
    simpa only [Homeomorph.symm_apply_apply] using collarFaceIdentification_native_inverse h

/-- Native radial coordinates transport the full actual original cone equivalence closure. -/
theorem conePiecesHomeomorph_eqvGen_iff (x y : ConePieces) :
    Relation.EqvGen ConeFaceIdentification x y ↔
      Relation.EqvGen CollarFaceIdentification (conePiecesHomeomorph x)
        (conePiecesHomeomorph y) := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ (coneFaceIdentification_coordinates h)
    | refl => exact Relation.EqvGen.refl _
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz
  · intro h
    have hl : ∀ (a b : CollarPieces), Relation.EqvGen CollarFaceIdentification a b →
        Relation.EqvGen ConeFaceIdentification (conePiecesHomeomorph.symm a)
          (conePiecesHomeomorph.symm b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact Relation.EqvGen.rel _ _ (collarFaceIdentification_native_inverse hab)
      | refl => exact Relation.EqvGen.refl _
      | symm a b h ih => exact ih.symm
      | trans a b c hab hbc ihab ihbc => exact Relation.EqvGen.trans _ _ _ ihab ihbc
    simpa only [Homeomorph.symm_apply_apply] using hl _ _ h

/-- The actual original vertex-cone quotient has the native radial boundary-side quotient topology. -/
def coneQuotientCoordinatesHomeomorph : ConeQuotient ≃ₜ CollarQuotient :=
  Homeomorph.Quotient.congr conePiecesHomeomorph conePiecesHomeomorph_eqvGen_iff

/-- The actual original vertex-cone face quotient is the radial interval times its native boundary link. -/
def coneQuotientHomeomorph : ConeQuotient ≃ₜ VertexLevel × BoundaryLink :=
  coneQuotientCoordinatesHomeomorph.trans collarQuotientHomeomorph

end TauCeti.FigureEight
