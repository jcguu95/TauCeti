/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeCoordinates

/-!
# Native simplex edge-sector coordinate homeomorphisms

The actual ordered longitudinal and transverse coordinates identify each native
simplex with its explicit closed affine coordinate region. This retains the
original simplex topology; passage to open glued edge neighborhoods is separate.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Recovered ordered weights satisfy the native total one equation throughout coordinate space. -/
theorem edgeSectorRecoveredWeights_total (n : Fin 6) (z : ℝ × (Fin 2 → ℝ)) :
    ∑ k, edgeSectorRecoveredWeights n z k = 1 := by
  simp only [Fin.sum_univ_four, edgeSectorRecoveredWeights]
  norm_num
  ring

/-- The actual closed affine coordinate image of a native edge-sector simplex. -/
def edgeSectorRegion (n : Fin 6) : Set (ℝ × (Fin 2 → ℝ)) :=
  {z | ∀ k, 0 ≤ edgeSectorRecoveredWeights n z k}

/-- Actual native simplex coordinates satisfy exactly the closed affine region inequalities. -/
theorem edgeSectorCoordinates_mem (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) : edgeSectorCoordinates c n x ∈ edgeSectorRegion n := by
  intro k
  rw [edgeSectorCoordinates_recover]
  exact x.weights_nonneg _

/-- The inverse edge-sector coordinates give the actual native standard simplex point. -/
def edgeSectorSimplex (c : Fin 2) (n : Fin 6) (z : edgeSectorRegion n) :
    Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (fun i =>
    edgeSectorRecoveredWeights n z.val ((edgeSectorPermutation c n).symm i))
  nonneg i := z.property _
  total := by
    have hs := Equiv.sum_comp (edgeSectorPermutation c n).symm
      (edgeSectorRecoveredWeights n z.val)
    have ht := hs.trans (edgeSectorRecoveredWeights_total n z.val)
    simpa [Finsupp.sum_fintype] using ht

/-- The inverse native simplex point retains exactly the recovered original vertex weights. -/
@[simp] theorem edgeSectorSimplex_weights (c : Fin 2) (n : Fin 6) (z : edgeSectorRegion n)
    (i : Fin 4) : (edgeSectorSimplex c n z).weights i =
      edgeSectorRecoveredWeights n z.val ((edgeSectorPermutation c n).symm i) := by
  simp [edgeSectorSimplex]

/-- The inverse actual simplex has precisely the recovered ordered native sector weights. -/
@[simp] theorem edgeSectorSimplex_orderedWeights (c : Fin 2) (n : Fin 6)
    (z : edgeSectorRegion n) (k : Fin 4) :
    edgeSectorOrderedWeights c n (edgeSectorSimplex c n z) k = edgeSectorRecoveredWeights n z.val k
      := by
  change (edgeSectorSimplex c n z).weights (edgeSectorOrder c n k) = _
  rw [edgeSectorSimplex_weights]
  have hp : edgeSectorOrder c n k = edgeSectorPermutation c n k := rfl
  rw [hp, Equiv.symm_apply_apply]

/-- Original longitudinal and transverse coordinates recover every point of the exact affine image.
-/
theorem edgeSectorSimplex_coordinates (c : Fin 2) (n : Fin 6) (z : edgeSectorRegion n) :
    edgeSectorCoordinates c n (edgeSectorSimplex c n z) = z.val := by
  apply Prod.ext
  · change edgeSectorOrderedWeights c n (edgeSectorSimplex c n z) 0 -
      edgeSectorOrderedWeights c n (edgeSectorSimplex c n z) 1 = z.val.1
    rw [edgeSectorSimplex_orderedWeights, edgeSectorSimplex_orderedWeights]
    simp [edgeSectorRecoveredWeights]
    ring
  · change edgeFanLinearMap n ![edgeSectorOrderedWeights c n (edgeSectorSimplex c n z) 2,
      edgeSectorOrderedWeights c n (edgeSectorSimplex c n z) 3] = z.val.2
    rw [edgeSectorSimplex_orderedWeights, edgeSectorSimplex_orderedWeights]
    have hv : ![edgeFanLinearInverse n z.val.2 0, edgeFanLinearInverse n z.val.2 1] =
        edgeFanLinearInverse n z.val.2 := by
      ext k; fin_cases k <;> rfl
    have hg := edgeFanLinear_right_inv n z.val.2
    rw [← hv] at hg
    simpa [edgeSectorRecoveredWeights] using hg

/-- The actual simplex sector coordinates are continuous in the native simplex topology. -/
theorem continuous_edgeSectorCoordinates (c : Fin 2) (n : Fin 6) :
    Continuous (edgeSectorCoordinates c n) := by
  have hw (k : Fin 4) : Continuous (fun x : Convexity.StdSimplex ℝ (Fin 4) =>
      edgeSectorOrderedWeights c n x k) :=
    Convexity.StdSimplex.continuous_weights_apply ℝ (edgeSectorOrder c n k)
  have hv : Continuous (fun x : Convexity.StdSimplex ℝ (Fin 4) =>
      ![edgeSectorOrderedWeights c n x 2, edgeSectorOrderedWeights c n x 3]) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact hw 2
    · exact hw 3
  exact ((hw 0).sub (hw 1)).prodMk ((continuous_edgeFanLinearMap n).comp hv)

/-- The original ordered inverse weights are continuous affine coordinate formulas. -/
theorem continuous_edgeSectorRecoveredWeights (n : Fin 6) :
    Continuous (edgeSectorRecoveredWeights n) := by
  have hv (k : Fin 2) : Continuous (fun z : ℝ × (Fin 2 → ℝ) => edgeFanLinearInverse n z.2 k) :=
    (continuous_apply k).comp ((continuous_edgeFanLinearInverse n).comp continuous_snd)
  apply continuous_pi
  intro k
  fin_cases k <;> dsimp only [edgeSectorRecoveredWeights]
  · exact (((continuous_const.sub (hv 0)).sub (hv 1)).add continuous_fst).div_const 2
  · exact (((continuous_const.sub (hv 0)).sub (hv 1)).sub continuous_fst).div_const 2
  · exact hv 0
  · exact hv 1

/-- The inverse coordinates are continuous in the actual native standard simplex topology. -/
theorem continuous_edgeSectorSimplex (c : Fin 2) (n : Fin 6) : Continuous (edgeSectorSimplex c n) :=
    by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro i
  have h : Continuous (fun z : edgeSectorRegion n =>
      edgeSectorRecoveredWeights n z.val ((edgeSectorPermutation c n).symm i)) :=
    (continuous_apply ((edgeSectorPermutation c n).symm i)).comp
    ((continuous_edgeSectorRecoveredWeights n).comp continuous_subtypeVal)
  simpa only [Function.comp_def, edgeSectorSimplex_weights] using h

/-- The actual native simplex is homeomorphic to its exact ordered affine edge-sector region. -/
def edgeSectorHomeomorph (c : Fin 2) (n : Fin 6) :
    Convexity.StdSimplex ℝ (Fin 4) ≃ₜ edgeSectorRegion n where
  toFun x := ⟨edgeSectorCoordinates c n x, edgeSectorCoordinates_mem c n x⟩
  invFun := edgeSectorSimplex c n
  left_inv x := by
    apply edgeSectorCoordinates_injective c n
    exact edgeSectorSimplex_coordinates c n _
  right_inv z := Subtype.ext (edgeSectorSimplex_coordinates c n z)
  continuous_toFun := (continuous_edgeSectorCoordinates c n).subtype_mk _
  continuous_invFun := continuous_edgeSectorSimplex c n

end TauCeti.FigureEight
