/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeStates

/-!
# Coordinates of actual open edge tubes

Ordered endpoint weights are bounded away from zero, while the sum of the two
transverse weights is small. Native cycle states carry these open subsets into
the same original simplex and retain their exact high-weight vertex pairs.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual open ordered-simplex tube used around an original edge point. -/
def edgeBaseTube (δ l r : ℝ) : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {z | δ < z.weights 0 ∧ δ < z.weights 1 ∧ z.weights 2 + z.weights 3 < δ ∧
    l < z.weights 0 - z.weights 1 ∧ z.weights 0 - z.weights 1 < r}

/-- Each actual ordered edge tube is open in the native standard simplex. -/
theorem isOpen_edgeBaseTube (δ l r : ℝ) : IsOpen (edgeBaseTube δ l r) := by
  have hw (i : Fin 4) := Convexity.StdSimplex.continuous_weights_apply ℝ i
  exact (isOpen_lt continuous_const (hw 0)).inter
    ((isOpen_lt continuous_const (hw 1)).inter
      ((isOpen_lt ((hw 2).add (hw 3)) continuous_const).inter
        ((isOpen_lt continuous_const ((hw 0).sub (hw 1))).inter
          (isOpen_lt ((hw 0).sub (hw 1)) continuous_const))))

/-- Each actual cycle state's affine permutation is a homeomorphism of the native simplex. -/
def edgeCycleStateSimplexHomeomorph (c : Fin 2) (n : Fin 6) :
    Convexity.StdSimplex ℝ (Fin 4) ≃ₜ Convexity.StdSimplex ℝ (Fin 4) where
  toFun z := z.map (edgeCycleState c n).2
  invFun z := z.map (edgeCycleState c n).2.symm
  left_inv z := by
    simp only [Convexity.StdSimplex.map_map, Equiv.symm_apply_apply]
    exact Convexity.StdSimplex.map_id z
  right_inv z := by
    simp only [Convexity.StdSimplex.map_map, Equiv.apply_symm_apply]
    exact Convexity.StdSimplex.map_id z
  continuous_toFun := Convexity.StdSimplex.continuous_map ℝ _
  continuous_invFun := Convexity.StdSimplex.continuous_map ℝ _

/-- Native cycle states recover the exact original ordered simplex weight in each actual sector slot. -/
theorem edgeCycleState_orderedWeights (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (k : Fin 4) :
    edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 k =
      z.weights ((edgeStateParity n).symm k) := by
  have hp : (edgeCycleState c n).2 ((edgeStateParity n).symm k) = edgeSectorOrder c n k := by
    change edgeSectorPermutation c n (edgeStateParity n ((edgeStateParity n).symm k)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change (faceStatePoint (edgeCycleState c n) z).2.weights (edgeSectorOrder c n k) = _
  rw [← hp]
  exact faceStatePoint_weights (edgeCycleState c n) z _

/-- An actual native tube point forces a positive transverse bound, including empty parameter choices. -/
theorem edgeBaseTube_radius_pos (δ l r : ℝ) (z : edgeBaseTube δ l r) : 0 < δ :=
  lt_of_le_of_lt (add_nonneg (z.val.weights_nonneg 2) (z.val.weights_nonneg 3)) z.property.2.2.1

/-- An actual native tube point forces its transverse bound below one half. -/
theorem edgeBaseTube_radius_lt_half (δ l r : ℝ) (z : edgeBaseTube δ l r) : δ < 1 / 2 := by
  have hs : z.val.weights 0 + z.val.weights 1 + z.val.weights 2 + z.val.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using z.val.total_of_fintype
  have h0 := z.property.1
  have h1 := z.property.2.1
  have h2 := z.val.weights_nonneg 2
  have h3 := z.val.weights_nonneg 3
  linarith

/-- Native tube endpoints are nonzero, so the original zero set contains only transverse vertices. -/
theorem edgeBaseTube_zeroVertices (δ l r : ℝ) (z : edgeBaseTube δ l r) :
    zeroVertices z.val ⊆ {2, 3} := by
  have hδ := edgeBaseTube_radius_pos δ l r z
  intro i hi
  have h0 := z.property.1
  have h1 := z.property.2.1
  fin_cases i <;> simp [zeroVertices] at hi ⊢ <;> linarith

/-- The ordered endpoint pair of a native state is exactly its actual physical edge. -/
theorem edgeCycleState_physicalEdge (c : Fin 2) (n : Fin 6) :
    ((edgeCycleState c n).1, {(edgeCycleState c n).2 0, (edgeCycleState c n).2 1}) =
      sectorEdge (edgeCycleSector c n) := by
  revert c n
  decide

/-- The actual high-weight vertices of a native tube are precisely its original ordered endpoints. -/
theorem edgeCycleState_highVertices (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (z : edgeBaseTube δ l r) (i : Fin 4) :
    δ < (faceStatePoint (edgeCycleState c n) z.val).2.weights i ↔
      i ∈ ({(edgeCycleState c n).2 0, (edgeCycleState c n).2 1} : Finset (Fin 4)) := by
  obtain ⟨k, rfl⟩ := (edgeCycleState c n).2.surjective i
  rw [faceStatePoint_weights]
  have h0 := z.property.1
  have h1 := z.property.2.1
  have ht := z.property.2.2.1
  have h2 := z.val.weights_nonneg 2
  have h3 := z.val.weights_nonneg 3
  simp only [Finset.mem_insert, Finset.mem_singleton, (edgeCycleState c n).2.injective.eq_iff]
  fin_cases k <;> norm_num <;> linarith

end TauCeti.FigureEight
