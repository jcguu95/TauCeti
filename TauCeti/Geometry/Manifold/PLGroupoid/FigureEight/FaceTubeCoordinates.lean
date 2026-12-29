/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTubeQuotient

/-!
# Native signed face-seam coordinates in the actual original quotient

The two actual tetrahedra receive opposite signs of their original missing
weight and retain the same two native tangential weights. The absolute normal
coordinate recovers the missing weight, and total one recovers the third
face weight. All original paths retain these actual coordinates.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Actual signed normal and two original tangential coordinates of a native face tube. -/
def faceTubeCoordinates (δ : ℝ) (x : FaceTubePieces δ) : ℝ × (Fin 2 → ℝ) :=
  (if x.1 then -x.2.val.weights 3 else x.2.val.weights 3, ![x.2.val.weights 0, x.2.val.weights 1])

/-- Actual native original weights recovered from the signed face-seam coordinates. -/
def faceTubeRecoveredWeights (q : ℝ × (Fin 2 → ℝ)) : Fin 4 → ℝ :=
  ![q.2 0, q.2 1, 1 - |q.1| - q.2 0 - q.2 1, |q.1|]

/-- The absolute normal coordinate retains the actual original missing weight. -/
theorem faceTubeCoordinates_radius (δ : ℝ) (x : FaceTubePieces δ) :
    |(faceTubeCoordinates δ x).1| = x.2.val.weights 3 := by
  rcases x with ⟨b, z⟩
  cases b <;> simp [faceTubeCoordinates, abs_of_nonneg (z.val.weights_nonneg 3)]

/-- Actual signed face-seam coordinates recover all original native simplex weights. -/
theorem faceTubeCoordinates_recover (δ : ℝ) (x : FaceTubePieces δ) :
    faceTubeRecoveredWeights (faceTubeCoordinates δ x) = fun k => x.2.val.weights k := by
  have hs : x.2.val.weights 0 + x.2.val.weights 1 + x.2.val.weights 2 + x.2.val.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using x.2.val.total_of_fintype
  funext k
  fin_cases k
  · rfl
  · rfl
  · change 1 - |(faceTubeCoordinates δ x).1| - x.2.val.weights 0 - x.2.val.weights 1 =
    x.2.val.weights 2
    rw [faceTubeCoordinates_radius]
    linarith
  · exact faceTubeCoordinates_radius δ x

/-- Equal actual signed coordinates determine the same native ordered base simplex. -/
theorem faceTubeCoordinates_base_eq (δ : ℝ) {x y : FaceTubePieces δ}
    (h : faceTubeCoordinates δ x = faceTubeCoordinates δ y) : x.2 = y.2 := by
  have hw := congrArg faceTubeRecoveredWeights h
  rw [faceTubeCoordinates_recover, faceTubeCoordinates_recover] at hw
  apply Subtype.ext
  apply Convexity.StdSimplex.ext
  ext k
  exact congrFun hw k

/-- Every full original face path retains the actual native ordered base simplex of a face tube. -/
theorem originalEqvGen_faceTube_base_eq (f : Fin 4) (δ : ℝ) (x y : FaceTubePieces δ)
    (h : Relation.EqvGen OriginalFaceIdentification (faceTubePiecesOriginal f δ x)
      (faceTubePiecesOriginal f δ y)) :
    x.2 = y.2 := by
  obtain ⟨b, hb⟩ := originalEqvGen_faceTwoStates f x.2.val (faceBaseTube_zeroVertices δ x.2) x.1 _ h
  have he : (⟨b, x.2⟩ : FaceTubePieces δ) = y := faceTubePiecesOriginal_injective f δ hb
  rw [← he]

/-- A nonzero missing weight makes an actual native face-tube point a positive original simplex
interior point. -/
theorem faceTube_missing_ne_zero_positive (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ)
    (hx : x.2.val.weights 3 ≠ 0) : (faceTubePiecesOriginal f δ x).2 ∈ positiveTetrahedron := by
  have hδ : 0 < δ := lt_of_le_of_lt (x.2.val.weights_nonneg 3) x.2.property.2
  have h0 : 0 < x.2.val.weights 0 := hδ.trans (x.2.property.1 0).1
  have h1 : 0 < x.2.val.weights 1 := hδ.trans (x.2.property.1 1).1
  have h2 : 0 < x.2.val.weights 2 := hδ.trans (x.2.property.1 2).1
  have h3 : 0 < x.2.val.weights 3 := lt_of_le_of_ne (x.2.val.weights_nonneg 3) hx.symm
  intro i
  obtain ⟨k, rfl⟩ := (faceTwoState f x.1).2.surjective i
  change 0 < (faceStatePoint (faceTwoState f x.1) x.2.val).2.weights ((faceTwoState f x.1).2 k)
  rw [faceStatePoint_weights]
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The actual signed normal and tangential coordinates are unchanged along every original face
path. -/
theorem originalEqvGen_faceTube_coordinates (f : Fin 4) (δ : ℝ) (x y : FaceTubePieces δ)
    (h : Relation.EqvGen OriginalFaceIdentification (faceTubePiecesOriginal f δ x)
      (faceTubePiecesOriginal f δ y)) :
    faceTubeCoordinates δ x = faceTubeCoordinates δ y := by
  by_cases hx : x.2.val.weights 3 = 0
  · have he := originalEqvGen_faceTube_base_eq f δ x y h
    simp [faceTubeCoordinates, ← he, hx]
  · have he := originalEqvGen_positive_eq h (faceTube_missing_ne_zero_positive f δ x hx)
    exact congrArg (faceTubeCoordinates δ) (faceTubePiecesOriginal_injective f δ he)

/-- Actual signed face-seam coordinates are continuous on each native piece. -/
theorem continuous_faceTubeCoordinates (δ : ℝ) : Continuous (faceTubeCoordinates δ) := by
  apply continuous_sigma
  intro b
  have hw (k : Fin 4) := (Convexity.StdSimplex.continuous_weights_apply ℝ k).comp
    (continuous_subtypeVal : Continuous (fun z : faceBaseTube δ => z.val))
  have ht : Continuous (fun z : faceBaseTube δ => ![z.val.weights 0, z.val.weights 1]) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact hw 0
    · exact hw 1
  cases b
  · exact (hw 3).prodMk ht
  · exact (hw 3).neg.prodMk ht

/-- Actual signed coordinates on the quotient by the unchanged original face-equivalence kernel. -/
def faceTubeQuotientCoordinates (f : Fin 4) (δ : ℝ) :
    FaceTubeQuotient f δ → ℝ × (Fin 2 → ℝ) := Quotient.lift (faceTubeCoordinates δ)
      (fun x y h => originalEqvGen_faceTube_coordinates f δ x y ((faceTubeSetoid_iff f δ x y).mp h))

/-- The actual native signed coordinates are continuous in their original-kernel quotient topology.
-/
theorem continuous_faceTubeQuotientCoordinates (f : Fin 4) (δ : ℝ) :
    Continuous (faceTubeQuotientCoordinates f δ) := (continuous_faceTubeCoordinates δ).quotient_lift
      _

end TauCeti.FigureEight
