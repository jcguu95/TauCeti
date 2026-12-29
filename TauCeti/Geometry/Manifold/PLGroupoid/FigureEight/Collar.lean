/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Boundary
public import Mathlib.Tactic.FieldSimp

/-!
# Vertex-cone coordinates for the deleted-vertex end

The radial coordinate is the original vertex weight. The transverse coordinate
is the same native link triangle as at the common truncation cutoff.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The radial levels strictly between a disjoint vertex-cone cutoff and the deleted vertex. -/
abbrev VertexLevel := Ioo (1 / 2 : ℝ) 1

/-- The original simplex's open vertex cone, with its ideal vertex deleted. -/
def vertexCone (i : Fin 4) : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {x | 1 / 2 < x.weights i ∧ x.weights i < 1}

/-- The original affine radial parametrization of a native vertex cone. -/
def vertexConeMap (i : Fin 4) (t : VertexLevel) (y : LinkTriangle i) :
    Convexity.StdSimplex ℝ (Fin 4) :=
  Convexity.convexCombPair t.val (1 - t.val) (by have h := t.property.1; linarith)
    (by have h := t.property.2; linarith) (by ring)
    (Convexity.StdSimplex.single i) (y.map (Subtype.val : {j : Fin 4 // j ≠ i} → Fin 4))

/-- The radial parametrization retains the original ideal-vertex weight. -/
@[simp] theorem vertexConeMap_vertex (i : Fin 4) (t : VertexLevel) (y : LinkTriangle i) :
    (vertexConeMap i t y).weights i = t.val := by
  have hi : i ∉ range (Subtype.val : {j : Fin 4 // j ≠ i} → Fin 4) := by
    rintro ⟨j, hj⟩
    exact j.property hj
  have hm : (y.map (Subtype.val : {j : Fin 4 // j ≠ i} → Fin 4)).weights i = 0 :=
    Finsupp.mapDomain_of_notMem_range y.weights i hi
  change (Finsupp.mapDomain Subtype.val y.weights) i = 0 at hm
  simp [vertexConeMap, Convexity.StdSimplex.weights_convexCombPair, hm]

/-- The transverse coordinates scale by the distance of the radial level from the vertex. -/
@[simp] theorem vertexConeMap_other (i : Fin 4) (t : VertexLevel) (y : LinkTriangle i)
    (j : Fin 4) (hj : j ≠ i) :
    (vertexConeMap i t y).weights j = (1 - t.val) * y.weights ⟨j, hj⟩ := by
  have hm : (y.map (Subtype.val : {j : Fin 4 // j ≠ i} → Fin 4)).weights j =
      y.weights ⟨j, hj⟩ :=
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective y.weights ⟨j, hj⟩
  change (Finsupp.mapDomain Subtype.val y.weights) j = y.weights ⟨j, hj⟩ at hm
  simp [vertexConeMap, Convexity.StdSimplex.weights_convexCombPair, hj, hm]

/-- Every radial parametrization point belongs to the original deleted-vertex cone. -/
theorem vertexConeMap_mem (i : Fin 4) (t : VertexLevel) (y : LinkTriangle i) :
    vertexConeMap i t y ∈ vertexCone i := by
  change 1 / 2 < (vertexConeMap i t y).weights i ∧
    (vertexConeMap i t y).weights i < 1
  rw [vertexConeMap_vertex]
  exact ⟨t.property.1, t.property.2⟩

/-- The inverse transverse coordinates normalize the remaining original vertex weights. -/
def vertexConeTriangle (i : Fin 4) (x : vertexCone i) : LinkTriangle i where
  weights := Finsupp.equivFunOnFinite.symm (fun j => x.val.weights j.val / (1 - x.val.weights i))
  nonneg j := by
    change 0 ≤ x.val.weights j.val / (1 - x.val.weights i)
    exact div_nonneg (x.val.weights_nonneg _) (by have h := x.property.2; linarith)
  total := by
    have h := Finset.sum_erase_add Finset.univ (fun j => x.val.weights j)
      (Finset.mem_univ i)
    have heq := Finset.sum_subtype (F := inferInstance) (p := fun j : Fin 4 => j ≠ i)
      (Finset.univ.erase i) (by intro j; simp [ne_comm]) (fun j => x.val.weights j)
    rw [heq, Convexity.StdSimplex.total_of_fintype] at h
    have hs : ∑ j : {j : Fin 4 // j ≠ i}, x.val.weights j.val = 1 - x.val.weights i := by
      linarith
    have hn : 1 - x.val.weights i ≠ 0 := by have h := x.property.2; linarith
    simp [div_eq_mul_inv, Finsupp.sum_fintype, ← Finset.sum_mul, hs, hn]

/-- The inverse cone map reads the same original barycentric coordinates. -/
@[simp] theorem vertexConeTriangle_weights (i : Fin 4) (x : vertexCone i)
    (j : {j : Fin 4 // j ≠ i}) :
    (vertexConeTriangle i x).weights j = x.val.weights j.val / (1 - x.val.weights i) := by
  simp [vertexConeTriangle]

/-- The cone parametrization is jointly continuous in radial and native triangle coordinates. -/
theorem continuous_vertexConeMap (i : Fin 4) :
    Continuous (fun x : VertexLevel × LinkTriangle i => vertexConeMap i x.1 x.2) := by
  have ht : Continuous (fun x : VertexLevel × LinkTriangle i => x.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hc : Continuous (fun _ : VertexLevel × LinkTriangle i => (1 : ℝ)) := continuous_const
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    convert ht using 1
    ext x
    exact vertexConeMap_vertex i x.1 x.2
  · convert (hc.sub ht).mul
      ((Convexity.StdSimplex.continuous_weights_apply ℝ
        (⟨j, hj⟩ : {j : Fin 4 // j ≠ i})).comp continuous_snd) using 1
    ext x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, vertexConeMap_other i _ _ j hj]

/-- The normalized transverse coordinates are continuous on the original deleted-vertex cone. -/
theorem continuous_vertexConeTriangle (i : Fin 4) : Continuous (vertexConeTriangle i) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ
    {j : Fin 4 // j ≠ i}).continuous_iff.mpr
  apply continuous_pi
  intro j
  have hn (x : vertexCone i) : 1 - x.val.weights i ≠ 0 := by
    have h := x.property.2
    linarith
  convert ((Convexity.StdSimplex.continuous_weights_apply ℝ j.val).comp continuous_subtypeVal).div
    (continuous_const.sub ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
      continuous_subtypeVal)) hn using 1
  ext x
  simp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply, vertexConeTriangle_weights]

/-- The inverse cone coordinates retain the original vertex weight as radial level. -/
def vertexConeInverse (i : Fin 4) (x : vertexCone i) : VertexLevel × LinkTriangle i :=
  (⟨x.val.weights i, x.property⟩, vertexConeTriangle i x)

/-- The inverse cone coordinates are continuous in the native subspace topology. -/
theorem continuous_vertexConeInverse (i : Fin 4) : Continuous (vertexConeInverse i) :=
  (((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtypeVal).subtype_mk
    (fun x => x.property)).prodMk (continuous_vertexConeTriangle i)

/-- The original vertex cone is homeomorphic to its radial levels times the native link triangle. -/
def vertexConeHomeomorph (i : Fin 4) : VertexLevel × LinkTriangle i ≃ₜ vertexCone i where
  toFun x := ⟨vertexConeMap i x.1 x.2, vertexConeMap_mem i x.1 x.2⟩
  invFun := vertexConeInverse i
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      exact vertexConeMap_vertex i x.1 x.2
    · apply Convexity.StdSimplex.ext
      ext j
      change (vertexConeTriangle i _).weights j = x.2.weights j
      rw [vertexConeTriangle_weights, vertexConeMap_other i x.1 x.2 j.val j.property,
        vertexConeMap_vertex]
      have hn : 1 - x.1.val ≠ 0 := by have h := x.1.property.2; linarith
      field_simp
  right_inv x := by
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext j
    by_cases hj : j = i
    · subst j
      exact vertexConeMap_vertex i _ _
    · rw [vertexConeMap_other i _ _ j hj]
      change (1 - x.val.weights i) * (vertexConeTriangle i x).weights ⟨j, hj⟩ = x.val.weights j
      rw [vertexConeTriangle_weights]
      have hn : 1 - x.val.weights i ≠ 0 := by have h := x.property.2; linarith
      change (1 - x.val.weights i) * (x.val.weights j / (1 - x.val.weights i)) = x.val.weights j
      field_simp
  continuous_toFun := (continuous_vertexConeMap i).subtype_mk _
  continuous_invFun := continuous_vertexConeInverse i

/-- At the common truncation level, the original cone map is the actual boundary triangle. -/
theorem vertexConeMap_cutoff (i : Fin 4) (y : LinkTriangle i) :
    vertexConeMap i ⟨3 / 4, by constructor <;> norm_num⟩ y = boundaryTriangleMap i y := by
  apply Convexity.StdSimplex.ext
  ext j
  by_cases hj : j = i
  · subst j
    rw [vertexConeMap_vertex, boundaryTriangleMap_vertex]
  · rw [vertexConeMap_other i _ y j hj, boundaryTriangleMap_other i y j hj]
    norm_num

/-- Every cone point avoids every original ideal vertex, including the other three vertices. -/
theorem vertexConeMap_weights_lt_one (i : Fin 4) (t : VertexLevel) (y : LinkTriangle i)
    (j : Fin 4) : (vertexConeMap i t y).weights j < 1 := by
  by_cases hj : j = i
  · subst j
    rw [vertexConeMap_vertex]
    exact t.property.2
  · rw [vertexConeMap_other i t y j hj]
    have hy : y.weights ⟨j, hj⟩ ≤ 1 := by simp
    have hy0 := y.weights_nonneg ⟨j, hj⟩
    have ht0 := t.property.1
    have ht1 := t.property.2
    nlinarith

/-- The four open vertex cones in either simplex are disjoint before face gluing. -/
theorem vertexCone_disjoint (i j : Fin 4) (hij : i ≠ j) : Disjoint (vertexCone i) (vertexCone j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset (Fin 4))) (fun k _ _ => x.weights_nonneg k)
  simp only [Finset.sum_pair hij, Convexity.StdSimplex.total_of_fintype] at h
  have hi' := hi.1
  have hj' := hj.1
  linarith

/-- A prescribed affine face map preserves the corresponding original vertex cone. -/
theorem simplexFaceMap_mem_vertexCone (f i : Fin 4) (x : vertexCone i) :
    simplexFaceMap f x.val ∈ vertexCone (facePerm f i) := by
  change 1 / 2 < (simplexFaceMap f x.val).weights (facePerm f i) ∧
    (simplexFaceMap f x.val).weights (facePerm f i) < 1
  rw [simplexFaceMap_weights]
  exact ⟨x.property.1, x.property.2⟩

/-- The same prescribed affine map acts on the original deleted-vertex cones. -/
def vertexConeFaceMap (f i : Fin 4) (x : vertexCone i) : vertexCone (facePerm f i) :=
  ⟨simplexFaceMap f x.val, simplexFaceMap_mem_vertexCone f i x⟩

/-- Truncation of the original radial coordinates commutes with each prescribed affine face map. -/
theorem vertexConeFaceMap_cutoff (f i : Fin 4) (x : vertexCone i) :
    boundaryTriangleMap (facePerm f i) (vertexConeTriangle (facePerm f i) (vertexConeFaceMap f i x)) =
      simplexFaceMap f (boundaryTriangleMap i (vertexConeTriangle i x)) := by
  apply Convexity.StdSimplex.ext
  ext j
  obtain ⟨k, rfl⟩ := (facePerm f).surjective j
  rw [simplexFaceMap_weights]
  by_cases hk : k = i
  · subst k
    rw [boundaryTriangleMap_vertex, boundaryTriangleMap_vertex]
  · have hp : facePerm f k ≠ facePerm f i := fun h => hk ((facePerm f).injective h)
    rw [boundaryTriangleMap_other _ _ _ hp, boundaryTriangleMap_other _ _ _ hk,
      vertexConeTriangle_weights, vertexConeTriangle_weights]
    change 1 / 4 * ((simplexFaceMap f x.val).weights (facePerm f k) /
      (1 - (simplexFaceMap f x.val).weights (facePerm f i))) =
        1 / 4 * (x.val.weights k / (1 - x.val.weights i))
    rw [simplexFaceMap_weights, simplexFaceMap_weights]

end TauCeti.FigureEight
