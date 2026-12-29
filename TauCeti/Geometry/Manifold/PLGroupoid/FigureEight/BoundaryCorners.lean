/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TriangleNormal

/-!
# Actual corner paths in the boundary-side quotient

All paths use the prescribed original face identifications of the native
truncation triangles. These are used to select fundamental-rectangle vertices.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- An original native cutoff triangle corner, retaining both original vertex labels. -/
def boundaryCorner (b : Bool) (i j : Fin 4) (hj : j ≠ i) : BoundaryLink :=
  Quotient.mk _ (b, ⟨i, (boundaryTriangleHomeomorph i)
    (Convexity.StdSimplex.single ⟨j, hj⟩)⟩)

/-- The exact native barycentric weights of an actual cutoff corner. -/
theorem boundaryCorner_weights (i j : Fin 4) (hj : j ≠ i) (k : Fin 4) :
    ((boundaryTriangleHomeomorph i) (Convexity.StdSimplex.single ⟨j, hj⟩)).val.weights k =
      (if k = i then (3 : ℝ) / 4 else 0) + (if k = j then (1 : ℝ) / 4 else 0) := by
  change (boundaryTriangleMap i (Convexity.StdSimplex.single ⟨j, hj⟩)).weights k = _
  by_cases hk : k = i
  · subst k
    rw [boundaryTriangleMap_vertex]
    simp [Ne.symm hj]
  · rw [boundaryTriangleMap_other i _ k hk]
    simp [hk, eq_comm, Finsupp.single_apply, Subtype.mk.injEq]

/-- An inherited face identifies its two native boundary corners with their prescribed images. -/
theorem boundaryCorner_glue (f i j : Fin 4) (hj : j ≠ i) (hif : i ≠ f) (hjf : j ≠ f) :
    boundaryCorner false i j hj =
      boundaryCorner true (facePerm f i) (facePerm f j)
        (fun h => hj ((facePerm f).injective h)) := by
  apply Quotient.sound
  apply Relation.EqvGen.rel
  apply BoundaryFaceIdentification.glue f
  · rw [boundaryCorner_weights]
    simp [Ne.symm hif, Ne.symm hjf]
  · intro k
    rw [boundaryCorner_weights, boundaryCorner_weights]
    simp [(facePerm f).injective.eq_iff]

/-- An ordered triangle vertex is precisely its original native cutoff corner. -/
theorem orderedBoundaryPiece_single (b : Bool) (i : Fin 4) (a : Fin 3) :
    Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
      (orderedBoundaryPiece b i (Convexity.StdSimplex.single a)) =
      boundaryCorner b i (tileVertex b i a) (tileVertex_ne b i a) := by
  simp [orderedBoundaryPiece, boundaryCorner, tileTriangleMap,
    Convexity.StdSimplex.map_single, tileVertexLink]

/-- The vertical residue of an original native cutoff corner in the four-unit lattice. -/
def boundaryCornerRow (b : Bool) (i j : Fin 4) : Fin 4 :=
  (if b then ![![0, 0, 0, 3], ![2, 0, 1, 2], ![2, 3, 0, 3], ![1, 0, 1, 0]]
    else ![![0, 0, 0, 1], ![2, 0, 3, 2], ![2, 1, 0, 1], ![3, 0, 3, 0]]) i j

/-- The finite corner residue is exactly the vertical residue of its prescribed development. -/
theorem boundaryCornerRow_eq_vertical_mod (b : Bool) (i j : Fin 4) :
    (boundaryCornerRow b i j : ℤ) = boundaryVertex b i j 1 % 4 := by
  revert b i j
  decide

/-- Actual prescribed corner paths from native triangle false 0 to a fundamental vertex. -/
theorem boundaryCorner_canonical_false_0 (j : Fin 4) (hj : j ≠ 0) :
    boundaryCorner false 0 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow false 0 j))
        (tileVertex false (tileRow false (boundaryCornerRow false 0 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · exact (hj rfl).elim
  · rfl
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 1 0 2 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 2
        0 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 1 0 3 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 0
        2 1 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle false 1 to a fundamental vertex. -/
theorem boundaryCorner_canonical_false_1 (j : Fin 4) (hj : j ≠ 1) :
    boundaryCorner false 1 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow false 1 j))
        (tileVertex false (tileRow false (boundaryCornerRow false 1 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · rfl
  · exact (hj rfl).elim
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 0 1 2 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 1
        3 0 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 0 1 3 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 3
        1 0 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle false 2 to a fundamental vertex. -/
theorem boundaryCorner_canonical_false_2 (j : Fin 4) (hj : j ≠ 2) :
    boundaryCorner false 2 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow false 2 j))
        (tileVertex false (tileRow false (boundaryCornerRow false 2 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 1 2 0 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 2
        1 0 (by decide) (by decide) (by decide)).symm
  · rfl
  · exact (hj rfl).elim
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 1 2 3 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 3
        2 1 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle false 3 to a fundamental vertex. -/
theorem boundaryCorner_canonical_false_3 (j : Fin 4) (hj : j ≠ 3) :
    boundaryCorner false 3 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow false 3 j))
        (tileVertex false (tileRow false (boundaryCornerRow false 3 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · rfl
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 0 3 1 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 3
        0 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      ((boundaryCorner_glue 0 3 2 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue 2
        3 0 (by decide) (by decide) (by decide)).symm
  · exact (hj rfl).elim

/-- Actual prescribed corner paths from native triangle true 0 to a fundamental vertex. -/
theorem boundaryCorner_canonical_true_0 (j : Fin 4) (hj : j ≠ 0) :
    boundaryCorner true 0 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow true 0 j))
        (tileVertex false (tileRow false (boundaryCornerRow true 0 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · exact (hj rfl).elim
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (((boundaryCorner_glue 3 0 2 (by decide) (by decide) (by decide)).symm).trans
        (boundaryCorner_glue 1 0 2 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue
        2 0 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 3 0 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 2 3 0 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle true 1 to a fundamental vertex. -/
theorem boundaryCorner_canonical_true_1 (j : Fin 4) (hj : j ≠ 1) :
    boundaryCorner true 1 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow true 1 j))
        (tileVertex false (tileRow false (boundaryCornerRow true 1 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (((boundaryCorner_glue 2 1 3 (by decide) (by decide) (by decide)).symm).trans
        (boundaryCorner_glue 0 1 3 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue
        3 1 0 (by decide) (by decide) (by decide)).symm
  · exact (hj rfl).elim
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 3 2 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 2 1 0 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle true 2 to a fundamental vertex. -/
theorem boundaryCorner_canonical_true_2 (j : Fin 4) (hj : j ≠ 2) :
    boundaryCorner true 2 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow true 2 j))
        (tileVertex false (tileRow false (boundaryCornerRow true 2 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 3 1 0 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (((boundaryCorner_glue 3 1 2 (by decide) (by decide) (by decide)).symm).trans
        (boundaryCorner_glue 0 1 2 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue
        1 3 0 (by decide) (by decide) (by decide)).symm
  · exact (hj rfl).elim
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 1 3 0 (by decide) (by decide) (by decide)).symm

/-- Actual prescribed corner paths from native triangle true 3 to a fundamental vertex. -/
theorem boundaryCorner_canonical_true_3 (j : Fin 4) (hj : j ≠ 3) :
    boundaryCorner true 3 j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow true 3 j))
        (tileVertex false (tileRow false (boundaryCornerRow true 3 j)) 0)
        (tileVertex_ne false _ 0) := by
  fin_cases j
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (((boundaryCorner_glue 2 0 3 (by decide) (by decide) (by decide)).symm).trans
        (boundaryCorner_glue 1 0 3 (by decide) (by decide) (by decide))).trans (boundaryCorner_glue
        0 2 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 2 0 1 (by decide) (by decide) (by decide)).symm
  · simpa [boundaryCornerRow, tileRow, tileVertex, facePerm] using
      (boundaryCorner_glue 0 2 1 (by decide) (by decide) (by decide)).symm
  · exact (hj rfl).elim

/-- Every actual cutoff corner has a prescribed-side path to its fundamental rectangle vertex. -/
theorem boundaryCorner_canonical (b : Bool) (i j : Fin 4) (hj : j ≠ i) :
    boundaryCorner b i j hj =
      boundaryCorner false (tileRow false (boundaryCornerRow b i j))
        (tileVertex false (tileRow false (boundaryCornerRow b i j)) 0)
        (tileVertex_ne false _ 0) := by
  cases b <;> fin_cases i
  · exact boundaryCorner_canonical_false_0 j hj
  · exact boundaryCorner_canonical_false_1 j hj
  · exact boundaryCorner_canonical_false_2 j hj
  · exact boundaryCorner_canonical_false_3 j hj
  · exact boundaryCorner_canonical_true_0 j hj
  · exact boundaryCorner_canonical_true_1 j hj
  · exact boundaryCorner_canonical_true_2 j hj
  · exact boundaryCorner_canonical_true_3 j hj

/-- Every ordered original triangle vertex equals an actual canonical lower-triangle vertex. -/
theorem orderedBoundaryVertex_canonical (b : Bool) (i : Fin 4) (a : Fin 3) :
    Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
      (orderedBoundaryPiece b i (Convexity.StdSimplex.single a)) =
    Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
      (orderedBoundaryPiece false (tileRow false (boundaryCornerRow b i (tileVertex b i a)))
        (Convexity.StdSimplex.single 0)) := by
  rw [orderedBoundaryPiece_single, orderedBoundaryPiece_single]
  exact boundaryCorner_canonical b i (tileVertex b i a) (tileVertex_ne b i a)

end TauCeti.FigureEight
