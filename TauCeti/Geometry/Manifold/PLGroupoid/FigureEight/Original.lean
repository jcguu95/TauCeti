/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Basic

/-!
# The original untruncated face quotient and its deleted-vertex carrier

This carrier uses the same native tetrahedra and prescribed affine face maps as
the compact core. Its eight original vertices represent a single ideal vertex.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The two original native tetrahedra before the inherited face identifications. -/
abbrev OriginalPieces := Bool × Convexity.StdSimplex ℝ (Fin 4)

/-- The original prescribed affine identifications on the four tetrahedron faces. -/
inductive OriginalFaceIdentification : OriginalPieces → OriginalPieces → Prop
  | glue (f : Fin 4) (x y : Convexity.StdSimplex ℝ (Fin 4))
      (onFace : x.weights f = 0)
      (coordinates : ∀ i, y.weights (facePerm f i) = x.weights i) :
      OriginalFaceIdentification (false, x) (true, y)

/-- The original untruncated face quotient, retaining its unique ideal vertex. -/
abbrev OriginalQuotient := Quotient (Relation.EqvGen.setoid OriginalFaceIdentification)

/-- A prescribed simplex face map respects the original native quotient. -/
theorem originalQuotient_mk_faceMap (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : x.weights f = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (false, x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (true, simplexFaceMap f x) :=
        by
  exact Quotient.sound (Relation.EqvGen.rel _ _
    (OriginalFaceIdentification.glue f x (simplexFaceMap f x) hx (simplexFaceMap_weights f x)))

/-- The quotient image of an original vertex in either tetrahedron. -/
def originalVertex (b : Bool) (i : Fin 4) : OriginalQuotient :=
  Quotient.mk _ (b, Convexity.StdSimplex.single i)

/-- The original ideal vertex is represented by the first vertex of the first tetrahedron. -/
def idealVertex : OriginalQuotient :=
  originalVertex false 0

/-- The prescribed affine simplex face map transports its original vertices. -/
@[simp] theorem simplexFaceMap_single (f i : Fin 4) :
    simplexFaceMap f (Convexity.StdSimplex.single i) = Convexity.StdSimplex.single (facePerm f i) :=
      by
  simp [simplexFaceMap]

/-- A vertex on a prescribed inherited face has the actual original face-identification relation. -/
private theorem originalSingleFaceIdentification (f i : Fin 4) (hif : i ≠ f) :
    OriginalFaceIdentification (false, Convexity.StdSimplex.single i)
      (true, Convexity.StdSimplex.single (facePerm f i)) := by
  simpa only [simplexFaceMap_single] using
    OriginalFaceIdentification.glue f (Convexity.StdSimplex.single i)
      (simplexFaceMap f (Convexity.StdSimplex.single i)) (by simp [hif])
      (simplexFaceMap_weights f (Convexity.StdSimplex.single i))

/-- All eight vertices of the two original tetrahedra represent the same ideal vertex. -/
theorem originalVertex_eq_idealVertex (b : Bool) (i : Fin 4) :
    originalVertex b i = idealVertex := by
  have h00 : originalVertex false 0 = originalVertex true 0 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 3 0 (by decide)))
  have h03 : originalVertex false 0 = originalVertex true 3 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 1 0 (by decide)))
  have h30 : originalVertex false 3 = originalVertex true 0 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 2 3 (by decide)))
  have h23 : originalVertex false 2 = originalVertex true 3 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 0 2 (by decide)))
  have h32 : originalVertex false 3 = originalVertex true 2 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 1 3 (by decide)))
  have h21 : originalVertex false 2 = originalVertex true 1 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 3 2 (by decide)))
  have h12 : originalVertex false 1 = originalVertex true 2 := by
    simpa [originalVertex, facePerm] using Quotient.sound (Relation.EqvGen.rel _ _
      (originalSingleFaceIdentification 0 1 (by decide)))
  change originalVertex b i = originalVertex false 0
  cases b <;> fin_cases i
  · rfl
  · exact h12.trans (h32.symm.trans (h30.trans h00.symm))
  · exact h23.trans h03.symm
  · exact h30.trans h00.symm
  · exact h00.symm
  · exact h21.symm.trans (h23.trans h03.symm)
  · exact h32.symm.trans (h30.trans h00.symm)
  · exact h03.symm

/-- The native simplex with all four original vertices deleted. -/
def deletedTetrahedron : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {x | ∀ i, x.weights i < 1}

/-- All prescribed affine face maps preserve the original deleted-vertex carrier. -/
theorem simplexFaceMap_mem_deleted (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : x ∈ deletedTetrahedron) : simplexFaceMap f x ∈ deletedTetrahedron := by
  intro i
  obtain ⟨j, rfl⟩ := (facePerm f).surjective i
  rw [simplexFaceMap_weights]
  exact hx j

/-- The original deleted-vertex tetrahedra before gluing, for the later geometric consumer. -/
abbrev DeletedPieces := Bool × deletedTetrahedron

end TauCeti.FigureEight
