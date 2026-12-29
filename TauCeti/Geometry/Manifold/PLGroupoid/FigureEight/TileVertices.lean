/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Tiles

/-!
# Ordered vertices of the eight fundamental triangles

The first, second and third vertices are the standard lower or upper triangle's
ordered vertices. The actual original tetrahedron labels are retained explicitly.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Original vertex labels in the standard order of each developed unit triangle. -/
def tileVertex (b : Bool) (i : Fin 4) (j : Fin 3) : Fin 4 :=
  (if b then ![![1, 3, 2], ![0, 2, 3], ![1, 0, 3], ![0, 1, 2]]
    else ![![1, 2, 3], ![0, 3, 2], ![1, 3, 0], ![0, 2, 1]]) i j

/-- None of the three triangle vertices is its truncated ideal vertex. -/
theorem tileVertex_ne (b : Bool) (i : Fin 4) (j : Fin 3) : tileVertex b i j ≠ i := by
  revert b i j
  decide

/-- The original vertex labels of an ordered tile are distinct. -/
theorem tileVertex_injective (b : Bool) (i : Fin 4) :
    Function.Injective (tileVertex b i) := by
  revert b i
  decide

/-- Ordered tile vertices mapped into the actual native link triangle's index set. -/
def tileVertexLink (b : Bool) (i : Fin 4) (j : Fin 3) : {k : Fin 4 // k ≠ i} :=
  ⟨tileVertex b i j, tileVertex_ne b i j⟩

/-- Every nontruncated vertex occurs in the ordered native link triangle. -/
theorem tileVertexLink_surjective (b : Bool) (i : Fin 4) :
    Function.Surjective (tileVertexLink b i) := by
  revert b i
  decide

/-- The ordered standard triangle parametrizes the original native truncation face. -/
def tileTriangleMap (b : Bool) (i : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 3)) : truncationFace i
    :=
  boundaryTriangleHomeomorph i (z.map (tileVertexLink b i))

/-- Ordered triangle parametrizations are continuous in the original native topology. -/
theorem continuous_tileTriangleMap (b : Bool) (i : Fin 4) : Continuous (tileTriangleMap b i) :=
  (boundaryTriangleHomeomorph i).continuous.comp
    (Convexity.StdSimplex.continuous_map ℝ (tileVertexLink b i))

/-- The standard three vertex labels are equivalent to the actual original link labels. -/
def tileVertexEquiv (b : Bool) (i : Fin 4) : Fin 3 ≃ {k : Fin 4 // k ≠ i} :=
  Equiv.ofBijective (tileVertexLink b i)
    ⟨fun _ _ h => tileVertex_injective b i (congrArg Subtype.val h), tileVertexLink_surjective b i⟩

/-- Each ordered standard triangle is homeomorphic to its actual original truncation face. -/
def tileTriangleHomeomorph (b : Bool) (i : Fin 4) :
    Convexity.StdSimplex ℝ (Fin 3) ≃ₜ truncationFace i where
  toFun := tileTriangleMap b i
  invFun x := ((boundaryTriangleHomeomorph i).symm x).map (tileVertexEquiv b i).symm
  left_inv z := by
    change ((boundaryTriangleHomeomorph i).symm
      ((boundaryTriangleHomeomorph i) (z.map (tileVertexEquiv b i)))).map
        (tileVertexEquiv b i).symm = z
    rw [Homeomorph.symm_apply_apply, Convexity.StdSimplex.map_map]
    simp only [Equiv.symm_apply_apply]
    exact Convexity.StdSimplex.map_id z
  right_inv x := by
    change (boundaryTriangleHomeomorph i)
      ((((boundaryTriangleHomeomorph i).symm x).map (tileVertexEquiv b i).symm).map
        (tileVertexEquiv b i)) = x
    rw [Convexity.StdSimplex.map_map]
    simp only [Equiv.apply_symm_apply]
    change (boundaryTriangleHomeomorph i)
      (((boundaryTriangleHomeomorph i).symm x).map id) = x
    rw [Convexity.StdSimplex.map_id, Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_tileTriangleMap b i
  continuous_invFun := (Convexity.StdSimplex.continuous_map ℝ (tileVertexEquiv b i).symm).comp
    (boundaryTriangleHomeomorph i).symm.continuous

/-- The affine development of an ordered native triangle is its vertex-weighted plane map. -/
theorem tileTriangleMap_development (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) (a : Fin 2) :
    boundaryDevelopment b i (tileTriangleMap b i z).val.weights a =
      ∑ j, z.weights j * (boundaryVertex b i (tileVertex b i j) a : ℝ) := by
  have hm : (z.map (tileVertexLink b i)).map Subtype.val = z.map (tileVertex b i) := by
    rw [Convexity.StdSimplex.map_map]
    rfl
  have hv : boundaryVertex b i i a = 0 := by
    cases b <;> fin_cases i <;> fin_cases a <;> rfl
  have heq (k : Fin 4) :
      4 * (tileTriangleMap b i z).val.weights k * (boundaryVertex b i k a : ℝ) =
        (Finsupp.mapDomain (tileVertex b i) z.weights) k * (boundaryVertex b i k a : ℝ) := by
    by_cases hk : k = i
    · subst k
      rw [hv]
      simp
    · have hs : (z.map (tileVertex b i)).weights k =
          (z.map (tileVertexLink b i)).weights ⟨k, hk⟩ := by
        rw [← hm]
        exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective
          (z.map (tileVertexLink b i)).weights ⟨k, hk⟩
      change 4 * (boundaryTriangleMap i (z.map (tileVertexLink b i))).weights k *
        (boundaryVertex b i k a : ℝ) = (z.map (tileVertex b i)).weights k *
          (boundaryVertex b i k a : ℝ)
      rw [boundaryTriangleMap_other i _ k hk, hs]
      ring
  have hsum := Finsupp.sum_mapDomain_index (f := tileVertex b i) (s := z.weights)
    (h := fun k r => r * (boundaryVertex b i k a : ℝ))
    (by intro k; simp) (by intro k r t; rw [add_mul])
  have hsum' : (∑ k, (Finsupp.mapDomain (tileVertex b i) z.weights) k *
      (boundaryVertex b i k a : ℝ)) =
      ∑ j, z.weights j * (boundaryVertex b i (tileVertex b i j) a : ℝ) := by
    simpa [Finsupp.sum_fintype] using hsum
  exact (Finset.sum_congr rfl (fun k _ => heq k)).trans hsum'

/-- The ordered vertex data gives the standard lower or upper unit-triangle coordinates. -/
theorem tileVertex_development (b : Bool) (i : Fin 4) (z : Fin 3 → ℝ) (hs : ∑ j, z j = 1) :
    ![∑ j, z j * (boundaryVertex b i (tileVertex b i j) 0 : ℝ),
      (∑ j, z j * (boundaryVertex b i (tileVertex b i j) 1 : ℝ)) + (tileShift b i : ℝ)] =
    (if b then ![1 - z 2, (tileRow b i : ℝ) + 1 - z 1]
      else ![z 1, (tileRow b i : ℝ) + z 2]) := by
  ext a
  cases b <;> fin_cases i <;> fin_cases a <;>
    norm_num [tileVertex, boundaryVertex, tileShift, tileRow, Fin.sum_univ_three] at * <;> linarith

/-- The ordered native triangle has the explicit standard lower or upper tile development. -/
theorem tileTriangleMap_tileDevelopment (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) :
    tileDevelopment b i (tileTriangleMap b i z).val.weights =
      (if b then ![1 - z.weights 2, (tileRow b i : ℝ) + 1 - z.weights 1]
        else ![z.weights 1, (tileRow b i : ℝ) + z.weights 2]) := by
  unfold tileDevelopment
  rw [tileTriangleMap_development, tileTriangleMap_development]
  exact tileVertex_development b i z.weights z.total_of_fintype

end TauCeti.FigureEight
