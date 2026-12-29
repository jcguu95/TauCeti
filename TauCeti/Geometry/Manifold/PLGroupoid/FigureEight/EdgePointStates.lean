/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeCoverage

/-!
# Actual physical-edge points in the native cycle states

Every two-vertex native simplex point is represented in one of the two real
six-sector cycles. The original endpoint positivity and transverse zeros are
retained in its actual ordered state coordinates, without a new carrier.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The inverse native state simplex has the original point's weight at the actual state vertex. -/
theorem edgeCycleState_inverse_weights (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (k : Fin 4) :
    ((edgeCycleStateSimplexHomeomorph c n).symm x).weights k = x.weights ((edgeCycleState c n).2 k)
      := by
  have he := (edgeCycleStateSimplexHomeomorph c n).apply_symm_apply x
  have hw := faceStatePoint_weights (edgeCycleState c n) ((edgeCycleStateSimplexHomeomorph c n).symm
    x) k
  change ((edgeCycleStateSimplexHomeomorph c n) ((edgeCycleStateSimplexHomeomorph c n).symm
    x)).weights
    ((edgeCycleState c n).2 k) = _ at hw
  rw [he] at hw
  exact hw.symm

/-- Positive weights on an actual physical edge give positive ordered state endpoint weights. -/
theorem edgeCycleState_inverse_endpoints (c : Fin 2) (n : Fin 6) (i j : Fin 4)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (hi : 0 < x.weights i) (hj : 0 < x.weights j)
    (hp : ({(edgeCycleState c n).2 0, (edgeCycleState c n).2 1} : Finset (Fin 4)) = {i, j}) :
    0 < ((edgeCycleStateSimplexHomeomorph c n).symm x).weights 0 ∧
      0 < ((edgeCycleStateSimplexHomeomorph c n).symm x).weights 1 := by
  have h0 : (edgeCycleState c n).2 0 ∈ ({i, j} : Finset (Fin 4)) := by rw [← hp]; simp
  have h1 : (edgeCycleState c n).2 1 ∈ ({i, j} : Finset (Fin 4)) := by rw [← hp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rw [edgeCycleState_inverse_weights, edgeCycleState_inverse_weights]
  constructor
  · rcases h0 with h0 | h0
    · rw [h0]
      exact hi
    · rw [h0]
      exact hj
  · rcases h1 with h1 | h1
    · rw [h1]
      exact hi
    · rw [h1]
      exact hj

/-- Native physical-edge support gives zero ordered transverse state weights. -/
theorem edgeCycleState_inverse_transverse (c : Fin 2) (n : Fin 6) (i j : Fin 4)
    (x : Convexity.StdSimplex ℝ (Fin 4))
    (hp : ({(edgeCycleState c n).2 0, (edgeCycleState c n).2 1} : Finset (Fin 4)) = {i, j})
    (hx : ∀ k, k ∉ ({i, j} : Finset (Fin 4)) → x.weights k = 0) :
    ((edgeCycleStateSimplexHomeomorph c n).symm x).weights 2 = 0 ∧
      ((edgeCycleStateSimplexHomeomorph c n).symm x).weights 3 = 0 := by
  have ht (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
      ((edgeCycleStateSimplexHomeomorph c n).symm x).weights k = 0 := by
    rw [edgeCycleState_inverse_weights]
    apply hx
    rw [← hp]
    simp only [Finset.mem_insert, Finset.mem_singleton, (edgeCycleState c n).2.injective.eq_iff]
    exact not_or.mpr ⟨hk0, hk1⟩
  exact ⟨ht 2 (by decide) (by decide), ht 3 (by decide) (by decide)⟩

/-- Every actual physical-edge simplex point has a genuine native cycle-state origin representative.
-/
theorem edgePoint_native_state (b : Bool) (i j : Fin 4) (hij : i ≠ j)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (hi : 0 < x.weights i) (hj : 0 < x.weights j)
    (hx : ∀ k, k ∉ ({i, j} : Finset (Fin 4)) → x.weights k = 0) :
    ∃ c : Fin 2, ∃ n : Fin 6, ∃ z : Convexity.StdSimplex ℝ (Fin 4),
      faceStatePoint (edgeCycleState c n) z = (b, x) ∧ 0 < z.weights 0 ∧ 0 < z.weights 1 ∧
      z.weights 2 = 0 ∧ z.weights 3 = 0 := by
  obtain ⟨c, n, he⟩ := edgeCycleSector_edge_cover b i j hij
  rw [← edgeCycleState_physicalEdge] at he
  have hb := congrArg Prod.fst he
  have hp := congrArg Prod.snd he
  let z := (edgeCycleStateSimplexHomeomorph c n).symm x
  obtain ⟨hz0, hz1⟩ := edgeCycleState_inverse_endpoints c n i j x hi hj hp
  obtain ⟨hz2, hz3⟩ := edgeCycleState_inverse_transverse c n i j x hp hx
  refine ⟨c, n, z, ?_, hz0, hz1, hz2, hz3⟩
  apply Prod.ext
  · exact hb
  · exact (edgeCycleStateSimplexHomeomorph c n).apply_symm_apply x

end TauCeti.FigureEight
