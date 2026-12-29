/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Basic

/-!
# The actual vertex-truncation faces

The eight boundary triangles are parametrized by native standard simplices.
Their embeddings have the explicit inverse obtained by multiplying the three
remaining weights by four. These parametrizations retain the face maps used
in Thurston's two-tetrahedron construction.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The triangular face cut out by truncating the vertex indexed by `i`. -/
def truncationFace (i : Fin 4) : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {x | x.weights i = 3 / 4}

/-- Each native link triangle embeds in the actual truncated tetrahedron. -/
theorem boundaryTriangleMap_mem_truncated (i : Fin 4) (y : LinkTriangle i) :
    boundaryTriangleMap i y ∈ truncatedTetrahedron := by
  simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq]
  intro j
  by_cases hj : j = i
  · subst j
    simp
  · rw [boundaryTriangleMap_other i y j hj]
    have hy : y.weights ⟨j, hj⟩ ≤ 1 := by simp
    linarith

/-- The link-triangle parametrization does not identify any of its points. -/
theorem boundaryTriangleMap_injective (i : Fin 4) :
    Function.Injective (boundaryTriangleMap i) := by
  intro y z h
  apply Convexity.StdSimplex.ext
  ext j
  have hj := congrArg (fun x : Convexity.StdSimplex ℝ (Fin 4) => x.weights j.val) h
  simp only [boundaryTriangleMap_other i _ j.val j.property] at hj
  linarith

/-- The actual link-triangle parametrization is continuous in the native topology. -/
theorem continuous_boundaryTriangleMap (i : Fin 4) :
    Continuous (boundaryTriangleMap i) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.comp_apply, boundaryTriangleMap_vertex] using continuous_const
  · simpa only [Function.comp_apply, Pi.mul_apply, boundaryTriangleMap_other i _ j hj] using
      (Convexity.StdSimplex.continuous_weights_apply ℝ
        (⟨j, hj⟩ : {j : Fin 4 // j ≠ i})).const_mul (1 / 4 : ℝ)

/-- The inverse affine coordinates on a truncation face. -/
def boundaryTriangleInverse (i : Fin 4) (x : truncationFace i) : LinkTriangle i where
  weights := Finsupp.equivFunOnFinite.symm (fun j => 4 * x.val.weights j.val)
  nonneg j := by
    change 0 ≤ 4 * x.val.weights j.val
    exact mul_nonneg (by norm_num) (x.val.weights_nonneg j.val)
  total := by
    have h := Finset.sum_erase_add Finset.univ (fun j => x.val.weights j)
      (Finset.mem_univ i)
    have heq := Finset.sum_subtype (F := inferInstance) (p := fun j : Fin 4 => j ≠ i)
      (Finset.univ.erase i)
      (by intro j; simp [ne_comm]) (fun j => x.val.weights j)
    rw [heq, Convexity.StdSimplex.total_of_fintype, x.property] at h
    have hs : ∑ j : {j : Fin 4 // j ≠ i}, x.val.weights j.val = 1 / 4 := by
      linarith
    simp [Finsupp.sum_fintype, ← Finset.mul_sum, hs]

/-- The inverse parametrization rescales each remaining barycentric coordinate. -/
@[simp] theorem boundaryTriangleInverse_weights (i : Fin 4) (x : truncationFace i)
    (j : {j : Fin 4 // j ≠ i}) :
    (boundaryTriangleInverse i x).weights j = 4 * x.val.weights j.val := by
  simp [boundaryTriangleInverse]

/-- The inverse affine coordinates are continuous in the native simplex topology. -/
theorem continuous_boundaryTriangleInverse (i : Fin 4) :
    Continuous (boundaryTriangleInverse i) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ
    {j : Fin 4 // j ≠ i}).continuous_iff.mpr
  apply continuous_pi
  intro j
  simpa only [Function.comp_apply, Pi.mul_apply, boundaryTriangleInverse_weights] using
    ((Convexity.StdSimplex.continuous_weights_apply ℝ j.val).comp
      continuous_subtypeVal).const_mul (4 : ℝ)

/-- Each of the eight actual truncation faces is homeomorphic to its native link triangle. -/
def boundaryTriangleHomeomorph (i : Fin 4) : LinkTriangle i ≃ₜ truncationFace i where
  toFun y := ⟨boundaryTriangleMap i y, boundaryTriangleMap_vertex i y⟩
  invFun := boundaryTriangleInverse i
  left_inv y := by
    apply Convexity.StdSimplex.ext
    ext j
    simp only [boundaryTriangleInverse_weights,
      boundaryTriangleMap_other i y j.val j.property]
    ring
  right_inv x := by
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext j
    by_cases hj : j = i
    · subst j
      rw [boundaryTriangleMap_vertex, x.property]
    · rw [boundaryTriangleMap_other i _ j hj, boundaryTriangleInverse_weights]
      ring
  continuous_toFun := (continuous_boundaryTriangleMap i).subtype_mk _
  continuous_invFun := continuous_boundaryTriangleInverse i

/-- A point of a truncation face satisfies every cutoff, not just its defining one. -/
theorem truncationFace_mem_truncated (i : Fin 4) (x : truncationFace i) :
    x.val ∈ truncatedTetrahedron := by
  have h := congrArg Subtype.val ((boundaryTriangleHomeomorph i).apply_symm_apply x)
  change boundaryTriangleMap i ((boundaryTriangleHomeomorph i).symm x) = x.val at h
  rw [← h]
  exact boundaryTriangleMap_mem_truncated i _

/-- The actual inclusion of a truncation face in its compact tetrahedron. -/
def truncationFaceInclusion (i : Fin 4) (x : truncationFace i) : truncatedTetrahedron :=
  ⟨x.val, truncationFace_mem_truncated i x⟩

/-- Inclusion of the truncation face respects the native subspace topologies. -/
theorem continuous_truncationFaceInclusion (i : Fin 4) :
    Continuous (truncationFaceInclusion i) :=
  continuous_subtypeVal.subtype_mk _

/-- A compact core point is represented by the actual native face quotient. -/
instance : CompactSpace CompactCore := inferInstance

end TauCeti.FigureEight
