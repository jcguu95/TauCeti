/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeKernel

/-!
# The actual open plane region of native edge-tube coordinates

The hexagonal gauge is the original transverse weight sum. Together with the
native total-one equation, the longitudinal coordinate recovers both endpoint
weights and gives the actual open coordinate region of the native tubes.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Actual native state coordinates retain the original ordered longitudinal difference. -/
theorem edgeCycleStateCoordinates_first (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) :
    (edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2).1 =
      z.weights 0 - z.weights 1 := by
  change edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 0 -
    edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 1 = _
  rw [edgeCycleState_orderedWeights, edgeCycleState_orderedWeights]
  have ho : (1 : Equiv.Perm (Fin 4)).symm = 1 := inv_one
  by_cases hn : n.val % 2 = 0 <;> norm_num [edgeStateParity, hn, ho, Equiv.Perm.one_apply,
    Equiv.swap_apply_def]

/-- Actual native state coordinates retain the original two transverse weights as their plane gauge.
-/
theorem edgeCycleStateCoordinates_radius (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) :
    edgeFanGauge (edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2).2 =
      z.weights 2 + z.weights 3 := by
  rw [edgeSectorCoordinates_radius, edgeCycleState_orderedWeights, edgeCycleState_orderedWeights]
  have ho : (1 : Equiv.Perm (Fin 4)).symm = 1 := inv_one
  by_cases hn : n.val % 2 = 0 <;> norm_num [edgeStateParity, hn, ho, Equiv.Perm.one_apply,
    Equiv.swap_apply_def]; ring

/-- Native state longitudinal and plane coordinates recover the exact two original endpoint weights.
-/
theorem edgeCycleStateCoordinates_endpoints (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) :
    let q := edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2
    (1 - edgeFanGauge q.2 + q.1) / 2 = z.weights 0 ∧
      (1 - edgeFanGauge q.2 - q.1) / 2 = z.weights 1 := by
  have hs : z.weights 0 + z.weights 1 + z.weights 2 + z.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using z.total_of_fintype
  dsimp only
  rw [edgeCycleStateCoordinates_first, edgeCycleStateCoordinates_radius]
  constructor <;> linarith

/-- The actual open longitudinal and transverse coordinate image of the native edge tubes. -/
def edgeTubePlaneRegion (δ l r : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {q | δ < (1 - edgeFanGauge q.2 + q.1) / 2 ∧ δ < (1 - edgeFanGauge q.2 - q.1) / 2 ∧
    edgeFanGauge q.2 < δ ∧ l < q.1 ∧ q.1 < r}

/-- The exact native edge-tube coordinate region is open in the actual three-dimensional coordinate
space. -/
theorem isOpen_edgeTubePlaneRegion (δ l r : ℝ) : IsOpen (edgeTubePlaneRegion δ l r) := by
  have hg := continuous_edgeFanGauge.comp (continuous_snd : Continuous (fun q : ℝ × (Fin 2 → ℝ) =>
    q.2))
  have h0 : Continuous (fun q : ℝ × (Fin 2 → ℝ) => (1 - edgeFanGauge q.2 + q.1) / 2) :=
    ((continuous_const.sub hg).add continuous_fst).div_const 2
  have h1 : Continuous (fun q : ℝ × (Fin 2 → ℝ) => (1 - edgeFanGauge q.2 - q.1) / 2) :=
    ((continuous_const.sub hg).sub continuous_fst).div_const 2
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter ((isOpen_lt hg continuous_const).inter
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst
        continuous_const))))

/-- Native tube membership is exactly membership of its actual coordinates in the open plane region.
-/
theorem edgeCycleStateCoordinates_mem_iff (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (z : Convexity.StdSimplex ℝ (Fin 4)) :
    edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 ∈ edgeTubePlaneRegion δ l r
      ↔
      z ∈ edgeBaseTube δ l r := by
  obtain ⟨h0, h1⟩ := edgeCycleStateCoordinates_endpoints c n z
  change (δ < _ ∧ δ < _ ∧ _ < δ ∧ l < _ ∧ _ < r) ↔ _
  rw [h0, h1, edgeCycleStateCoordinates_first, edgeCycleStateCoordinates_radius]
  rfl

/-- Every actual native tube piece has its exact coordinates in the actual open plane region. -/
theorem edgeTubeCoordinates_mem (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) :
    edgeTubeCoordinates c δ l r x ∈ edgeTubePlaneRegion δ l r :=
  (edgeCycleStateCoordinates_mem_iff c x.1 δ l r x.2.val).mpr x.2.property

/-- The unchanged original tube quotient coordinates lie in their actual open plane region. -/
theorem edgeTubeQuotientCoordinates_mem (c : Fin 2) (δ l r : ℝ)
    (q : EdgeTubeQuotient c δ l r) : edgeTubeQuotientCoordinates c δ l r q ∈ edgeTubePlaneRegion δ l
      r := by
  induction q using Quotient.inductionOn with
  | h x => exact edgeTubeCoordinates_mem c δ l r x

end TauCeti.FigureEight
