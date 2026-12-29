/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TileVertices

/-!
# The inverse coordinates of the eight fundamental triangles

The actual truncation faces are compared with the closed lower and upper unit
triangles in the periodic rectangle, using their original ordered vertex labels.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The standard barycentric coordinates in a specified fundamental triangle. -/
def tileWeights (b : Bool) (i : Fin 4) (z : Fin 2 → ℝ) : Fin 3 → ℝ :=
  if b then ![z 0 + z 1 - (tileRow b i : ℝ) - 1, (tileRow b i : ℝ) + 1 - z 1, 1 - z 0]
    else ![1 - z 0 - z 1 + (tileRow b i : ℝ), z 0, z 1 - (tileRow b i : ℝ)]

/-- Points of the closed fundamental triangle have nonnegative barycentric coordinates. -/
theorem tileWeights_nonneg (b : Bool) (i : Fin 4) (z : Fin 2 → ℝ)
    (hz : z ∈ tileTriangle b i) (j : Fin 3) : 0 ≤ tileWeights b i z j := by
  rcases hz with ⟨hu0, hu1, hv0, hv1, hd⟩
  cases b <;> fin_cases j <;> norm_num [tileWeights] at * <;> linarith

/-- The standard barycentric coordinates sum to one on either triangular half-plane. -/
theorem tileWeights_total (b : Bool) (i : Fin 4) (z : Fin 2 → ℝ) :
    ∑ j, tileWeights b i z j = 1 := by
  cases b <;> simp only [tileWeights, Fin.sum_univ_three] <;> norm_num <;> ring

/-- The inverse native standard triangle coordinates of a point in a fundamental triangle. -/
def tileTriangleInverse (b : Bool) (i : Fin 4) (z : tileTriangle b i) :
    Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (tileWeights b i z.val)
  nonneg j := tileWeights_nonneg b i z.val z.property j
  total := by simp [Finsupp.sum_fintype, tileWeights_total]

/-- The inverse plane coordinates use the explicit standard barycentric weights. -/
@[simp] theorem tileTriangleInverse_weights (b : Bool) (i : Fin 4) (z : tileTriangle b i)
    (j : Fin 3) : (tileTriangleInverse b i z).weights j = tileWeights b i z.val j := by
  simp [tileTriangleInverse]

/-- Developing the inverse barycentric coordinates returns the original plane point. -/
theorem tileTriangleInverse_development (b : Bool) (i : Fin 4) (z : tileTriangle b i) :
    tileDevelopment b i (tileTriangleMap b i (tileTriangleInverse b i z)).val.weights = z.val := by
  rw [tileTriangleMap_tileDevelopment]
  ext a
  cases b <;> fin_cases a <;> simp [tileTriangleInverse_weights, tileWeights]

/-- Inverse plane coordinates recover every ordered native triangle point. -/
theorem tileTriangleInverse_left_inv (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) :
    tileTriangleInverse b i ⟨tileDevelopment b i (tileTriangleMap b i z).val.weights,
      tileDevelopment_mem b i (tileTriangleMap b i z)⟩ = z := by
  have hs : z.weights 0 + z.weights 1 + z.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using z.total_of_fintype
  apply Convexity.StdSimplex.ext
  ext j
  rw [tileTriangleInverse_weights]
  change tileWeights b i (tileDevelopment b i (tileTriangleMap b i z).val.weights) j = z.weights j
  rw [tileTriangleMap_tileDevelopment]
  cases b <;> fin_cases j <;> norm_num [tileWeights] <;> linarith

/-- The original affine development into a fundamental triangle is continuous. -/
theorem continuous_tileDevelopment (b : Bool) (i : Fin 4) :
    Continuous (fun x : truncationFace i => tileDevelopment b i x.val.weights) := by
  apply continuous_pi
  intro a
  fin_cases a
  · exact continuous_boundaryDevelopment b i 0
  · exact (continuous_boundaryDevelopment b i 1).add_const (tileShift b i : ℝ)

/-- The explicit inverse barycentric coordinates are continuous on the fundamental triangle. -/
theorem continuous_tileTriangleInverse (b : Bool) (i : Fin 4) :
    Continuous (tileTriangleInverse b i) := by
  have hc (c : ℝ) : Continuous (fun _ : tileTriangle b i => c) := continuous_const
  have h0 : Continuous (fun z : tileTriangle b i => z.val 0) :=
    (continuous_apply 0).comp continuous_subtypeVal
  have h1 : Continuous (fun z : tileTriangle b i => z.val 1) :=
    (continuous_apply 1).comp continuous_subtypeVal
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous (fun z : tileTriangle b i => tileWeights b i z.val j)
  cases b <;> fin_cases j <;> dsimp [tileWeights]
  · exact (((hc 1).sub h0).sub h1).add (hc (tileRow false i : ℝ))
  · exact h0
  · exact h1.sub (hc (tileRow false i : ℝ))
  · exact ((h0.add h1).sub (hc (tileRow true i : ℝ))).sub (hc 1)
  · exact (hc ((tileRow true i : ℝ) + 1)).sub h1
  · exact (hc 1).sub h0

/-- Each actual original truncation face is homeomorphic to its specified closed fundamental tile.
-/
def tileDevelopmentHomeomorph (b : Bool) (i : Fin 4) : truncationFace i ≃ₜ tileTriangle b i where
  toFun x := ⟨tileDevelopment b i x.val.weights, tileDevelopment_mem b i x⟩
  invFun z := tileTriangleMap b i (tileTriangleInverse b i z)
  left_inv x := by
    let z := (tileTriangleHomeomorph b i).symm x
    have hx : tileTriangleMap b i z = x := (tileTriangleHomeomorph b i).apply_symm_apply x
    have h := congrArg (tileTriangleMap b i) (tileTriangleInverse_left_inv b i z)
    simpa only [hx] using h
  right_inv z := by
    apply Subtype.ext
    exact tileTriangleInverse_development b i z
  continuous_toFun := (continuous_tileDevelopment b i).subtype_mk _
  continuous_invFun := (continuous_tileTriangleMap b i).comp (continuous_tileTriangleInverse b i)

end TauCeti.FigureEight
