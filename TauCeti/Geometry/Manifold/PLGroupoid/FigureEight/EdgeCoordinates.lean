/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeFanGauge
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Original

/-!
# Affine coordinates on the actual ordered edge sectors

The original ordered endpoints supply a longitudinal coordinate. The exit and
entry face weights supply the two transverse fan coordinates. These formulas
retain and recover all four weights of the actual native simplex; the quotient
edge neighborhoods and atlas coverage are separate subsequent constructions.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The native ordered endpoints, exit face and entry face of a prescribed edge sector. -/
def edgeSectorOrder (c : Fin 2) (n : Fin 6) : Fin 4 → Fin 4 :=
  let s := edgeCycleSector c n
  ![s.2.1, s.2.2.1, otherFace s.2.1 s.2.2.1 s.2.2.2, s.2.2.2]

/-- Each actual edge sector orders all four native vertices without repetition. -/
theorem edgeSectorOrder_bijective (c : Fin 2) (n : Fin 6) :
    Function.Bijective (edgeSectorOrder c n) := by
  revert c n
  decide

/-- The actual native vertex order of each prescribed cyclic edge sector. -/
def edgeSectorPermutation (c : Fin 2) (n : Fin 6) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (edgeSectorOrder c n) (edgeSectorOrder_bijective c n)

/-- The consecutive native edge-sector crossing includes the final-to-first seam. -/
theorem edgeCycleSector_step (c : Fin 2) (n : Fin 6) :
    sectorStep (edgeCycleSector c n) = edgeCycleSector c (n + 1) := by
  revert c n
  decide

/-- Native simplex weights in the prescribed ordered-endpoint and transverse-face order. -/
def edgeSectorOrderedWeights (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) : Fin 4 → ℝ := fun k => x.weights (edgeSectorOrder c n k)

/-- The actual ordered endpoint and transverse weights retain the native total one equation. -/
theorem edgeSectorOrderedWeights_total (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) :
    edgeSectorOrderedWeights c n x 0 + edgeSectorOrderedWeights c n x 1 +
      edgeSectorOrderedWeights c n x 2 + edgeSectorOrderedWeights c n x 3 = 1 := by
  have hs := Equiv.sum_comp (edgeSectorPermutation c n) (fun k => x.weights k)
  have ht := x.total_of_fintype
  rw [← hs] at ht
  simpa [Fin.sum_univ_four, edgeSectorPermutation, edgeSectorOrderedWeights] using ht

/-- The native longitudinal endpoint difference and the actual transverse fan unfolding. -/
def edgeSectorCoordinates (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) : ℝ × (Fin 2 → ℝ) :=
  let w := edgeSectorOrderedWeights c n x
  (w 0 - w 1, edgeFanLinearMap n ![w 2, w 3])

/-- The exact affine recovery formula for the ordered original simplex weights. -/
def edgeSectorRecoveredWeights (n : Fin 6) (z : ℝ × (Fin 2 → ℝ)) : Fin 4 → ℝ :=
  let v := edgeFanLinearInverse n z.2
  ![(1 - v 0 - v 1 + z.1) / 2, (1 - v 0 - v 1 - z.1) / 2, v 0, v 1]

/-- The actual longitudinal and transverse unfolding recovers every native simplex weight. -/
theorem edgeSectorCoordinates_recover (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) :
    edgeSectorRecoveredWeights n (edgeSectorCoordinates c n x) = edgeSectorOrderedWeights c n x :=
      by
  have hs := edgeSectorOrderedWeights_total c n x
  have hv := edgeFanLinear_left_inv n ![edgeSectorOrderedWeights c n x 2, edgeSectorOrderedWeights c
    n x 3]
  dsimp only [edgeSectorRecoveredWeights, edgeSectorCoordinates]
  rw [hv]
  ext k
  fin_cases k <;> simp <;> linarith

/-- Every native sector's affine unfolding is injective on the original standard simplex. -/
theorem edgeSectorCoordinates_injective (c : Fin 2) (n : Fin 6) :
    Function.Injective (edgeSectorCoordinates c n) := by
  intro x y h
  have hw := congrArg (edgeSectorRecoveredWeights n) h
  rw [edgeSectorCoordinates_recover, edgeSectorCoordinates_recover] at hw
  apply Convexity.StdSimplex.ext
  ext i
  obtain ⟨k, rfl⟩ := (edgeSectorOrder_bijective c n).2 i
  exact congrFun hw k

/-- The actual simplex-to-fan unfolding retains the sum of its native transverse face weights. -/
theorem edgeSectorCoordinates_radius (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) :
    edgeFanGauge (edgeSectorCoordinates c n x).2 =
      edgeSectorOrderedWeights c n x 2 + edgeSectorOrderedWeights c n x 3 := by
  let v : EdgeOrthant := ⟨![edgeSectorOrderedWeights c n x 2, edgeSectorOrderedWeights c n x 3],
    by intro k; fin_cases k <;> exact x.weights_nonneg _⟩
  exact edgeFanGauge_linear n v

end TauCeti.FigureEight
