/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Collar

/-!
# Affine developments in the original radial cone

The original barycentric development changes across a prescribed face by a
translation linear in the original radial weight. It is the scaled native
boundary development, giving the original affine formulas needed for PL collar
charts rather than an assumed PL property of normalized radial coordinates.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The unused self-vertex slot of every original developed cutoff triangle is zero. -/
private theorem boundaryVertex_self_zero (b : Bool) (i : Fin 4) (a : Fin 2) :
    boundaryVertex b i i a = 0 := by
  revert b i a
  decide

/-- The same original barycentric affine development has face shifts linear in the original vertex weight. -/
theorem boundaryDevelopment_face_radial (f i : Fin 4) (x : Fin 4 → ℝ)
    (hif : i ≠ f) (hf : x f = 0) (hs : ∑ j, x j = 1) (a : Fin 2) :
    boundaryDevelopment true (facePerm f i) (faceCoordinates f x) a -
      boundaryDevelopment false i x a = 4 * (1 - x i) * (boundaryShift f i a : ℝ) := by
  fin_cases f <;> fin_cases i <;> fin_cases a <;>
    norm_num [boundaryDevelopment, boundaryShift, otherFace, faceCoordinates, facePerm,
      boundaryVertex, Fin.sum_univ_four] at * <;> linarith

/-- The original native cone development is the boundary development scaled by its original transverse mass. -/
theorem boundaryDevelopment_vertexCone_scale (b : Bool) (i : Fin 4) (x : vertexCone i) (a : Fin 2) :
    boundaryDevelopment b i x.val.weights a = 4 * (1 - x.val.weights i) *
      boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights a := by
  have hn : 1 - x.val.weights i ≠ 0 := by have h := x.property.2; linarith
  rw [boundaryDevelopment, boundaryDevelopment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    rw [boundaryVertex_self_zero]
    simp
  · rw [boundaryTriangleMap_other i _ j hj, vertexConeTriangle_weights]
    field_simp

/-- The actual original cone-side affine face shift is linear in its native radial coordinate. -/
theorem boundaryDevelopment_vertexCone_face (f i : Fin 4) (x : vertexCone i)
    (onFace : x.val.weights f = 0) (a : Fin 2) :
    boundaryDevelopment true (facePerm f i) (simplexFaceMap f x.val).weights a -
      boundaryDevelopment false i x.val.weights a =
        4 * (1 - x.val.weights i) * (boundaryShift f i a : ℝ) := by
  have hif : i ≠ f := by
    intro h
    subst f
    have hp := x.property.1
    rw [onFace] at hp
    norm_num at hp
  have hw : ((simplexFaceMap f x.val).weights : Fin 4 → ℝ) = faceCoordinates f x.val.weights := by
    funext j
    obtain ⟨k, rfl⟩ := (facePerm f).surjective j
    rw [simplexFaceMap_weights, faceCoordinates_image]
  rw [hw]
  exact boundaryDevelopment_face_radial f i x.val.weights hif onFace
    (Convexity.StdSimplex.total_of_fintype x.val) a

end TauCeti.FigureEight
