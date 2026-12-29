/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryInverseAffine

/-!
# Actual bounded original boundary developments

Every one of the eight original truncation triangles has horizontal developed
coordinate in zero through one and vertical coordinate in minus two through
three. The original normalized cone development has exactly these same real
bounds. They bound the actual integer period branches of the four native
boundary charts.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- All eight actual original truncation developments lie in the same explicit native lattice
rectangle. -/
theorem boundaryDevelopment_truncation_bounds (b : Bool) (i : Fin 4) (x : truncationFace i) :
    0 ≤ boundaryDevelopment b i x.val.weights 0 ∧ boundaryDevelopment b i x.val.weights 0 ≤ 1 ∧
      -2 ≤ boundaryDevelopment b i x.val.weights 1 ∧ boundaryDevelopment b i x.val.weights 1 ≤ 3 :=
        by
  have h0 := x.val.weights_nonneg 0
  have h1 := x.val.weights_nonneg 1
  have h2 := x.val.weights_nonneg 2
  have h3 := x.val.weights_nonneg 3
  have hs : x.val.weights 0 + x.val.weights 1 + x.val.weights 2 + x.val.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using x.val.total_of_fintype
  have hi : x.val.weights i = 3 / 4 := x.property
  cases b <;> fin_cases i <;>
    norm_num [boundaryDevelopment, boundaryVertex, Fin.sum_univ_four] at hi ⊢
  all_goals
    repeat' apply And.intro
    all_goals linarith

/-- The actual original normalized cone coordinates equal their genuine original truncation-triangle
development. -/
theorem boundaryNormalizedPlane_vertexCone (b : Bool) (i : Fin 4) (x : vertexCone i) :
    boundaryNormalizedPlane b i x.val.weights =
      (boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights 0,
        boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights 1) := by
  have hn : 1 - x.val.weights i ≠ 0 := by have h := x.property.2; linarith
  apply Prod.ext <;> dsimp only [boundaryNormalizedPlane] <;> rw [boundaryDevelopmentCLM_apply,
    boundaryDevelopment_vertexCone_scale] <;> field_simp [hn]

/-- The actual original normalized native cone coordinates have the same explicit lattice bounds. -/
theorem boundaryNormalizedPlane_bounds (b : Bool) (i : Fin 4) (x : vertexCone i) :
    0 ≤ (boundaryNormalizedPlane b i x.val.weights).1 ∧ (boundaryNormalizedPlane b i
      x.val.weights).1 ≤ 1 ∧
      -2 ≤ (boundaryNormalizedPlane b i x.val.weights).2 ∧ (boundaryNormalizedPlane b i
        x.val.weights).2 ≤ 3 := by
  rw [boundaryNormalizedPlane_vertexCone]
  exact boundaryDevelopment_truncation_bounds b i (boundaryTriangleHomeomorph i (vertexConeTriangle
    i x))

end TauCeti.FigureEight
