/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeCoordinates
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Original

/-!
# Original vertex-cone face identifications

The same four prescribed affine face maps retain the original radial level and
induce the actual cutoff-side identifications in native transverse coordinates.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Inclusion of the actual native cone pieces in the original untruncated tetrahedra. -/
def conePiecesOriginal (x : ConePieces) : OriginalPieces := (x.1, x.2.2.val)

/-- The prescribed original face maps on the actual indexed native vertex cones. -/
inductive ConeFaceIdentification : ConePieces → ConePieces → Prop
  | glue (f i : Fin 4) (x : vertexCone i) (y : vertexCone (facePerm f i))
      (onFace : x.val.weights f = 0)
      (coordinates : ∀ j, y.val.weights (facePerm f j) = x.val.weights j) :
      ConeFaceIdentification (false, ⟨i, x⟩) (true, ⟨facePerm f i, y⟩)

/-- Each original cone-side gluing is a prescribed face gluing in the same original quotient. -/
theorem coneFaceIdentification_original {x y : ConePieces}
    (h : ConeFaceIdentification x y) :
    OriginalFaceIdentification (conePiecesOriginal x) (conePiecesOriginal y) := by
  cases h with
  | glue f _ x y onFace coordinates =>
    exact OriginalFaceIdentification.glue f x.val y.val onFace coordinates

/-- Native cone-side gluing induces the actual cutoff-side gluing at the same radial level. -/
theorem coneFaceIdentification_coordinates {x y : ConePieces}
    (h : ConeFaceIdentification x y) :
    CollarFaceIdentification (conePiecesHomeomorph x) (conePiecesHomeomorph y) := by
  cases h with
  | glue f i x y onFace coordinates =>
    have hy : y = vertexConeFaceMap f i x := by
      apply Subtype.ext
      apply Convexity.StdSimplex.ext
      ext j
      obtain ⟨k, rfl⟩ := (facePerm f).surjective j
      change y.val.weights (facePerm f k) = (simplexFaceMap f x.val).weights (facePerm f k)
      rw [simplexFaceMap_weights]
      exact coordinates k
    subst y
    have ht : (vertexConeInverse (facePerm f i) (vertexConeFaceMap f i x)).1 =
        (vertexConeInverse i x).1 := by
      apply Subtype.ext
      exact simplexFaceMap_weights f x.val i
    change CollarFaceIdentification
      ((vertexConeInverse i x).1, (false, ⟨i, boundaryTriangleHomeomorph i (vertexConeTriangle i
        x)⟩))
      ((vertexConeInverse (facePerm f i) (vertexConeFaceMap f i x)).1,
        (true, ⟨facePerm f i, boundaryTriangleHomeomorph (facePerm f i)
          (vertexConeTriangle (facePerm f i) (vertexConeFaceMap f i x))⟩))
    rw [ht]
    apply CollarFaceIdentification.glue
    apply BoundaryFaceIdentification.glue f i
    · have hfi : f ≠ i := by
        intro heq
        subst f
        have hp := x.property.1
        rw [onFace] at hp
        norm_num at hp
      change (boundaryTriangleMap i (vertexConeTriangle i x)).weights f = 0
      rw [boundaryTriangleMap_other i _ f hfi, vertexConeTriangle_weights]
      rw [onFace]
      simp
    · intro j
      change (boundaryTriangleMap (facePerm f i)
        (vertexConeTriangle (facePerm f i) (vertexConeFaceMap f i x))).weights
          (facePerm f j) = (boundaryTriangleMap i (vertexConeTriangle i x)).weights j
      rw [vertexConeFaceMap_cutoff, simplexFaceMap_weights]

end TauCeti.FigureEight
