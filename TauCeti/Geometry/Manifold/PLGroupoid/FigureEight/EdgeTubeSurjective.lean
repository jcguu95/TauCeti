/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeRegion

/-!
# Exact open plane image of the actual native edge tubes

Every point of the explicit open plane region is realized by an actual original
simplex point in one of the native edge tubes. The construction uses the genuine
six-orthant plane covering and the native inverse simplex coordinates.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Plane-region points in a native closed orthant satisfy all actual inverse simplex inequalities.
-/
theorem edgeTubePlaneRegion_sector_mem (n : Fin 6) (δ l r : ℝ)
    (q : edgeTubePlaneRegion δ l r) (hv : ∀ k, 0 ≤ edgeFanLinearInverse n q.val.2 k) :
    q.val ∈ edgeSectorRegion n := by
  have hδ : 0 < δ := lt_of_le_of_lt
    ((abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))) q.property.2.2.1
  let v : EdgeOrthant := ⟨edgeFanLinearInverse n q.val.2, hv⟩
  have hg := edgeFanGauge_linear n v
  change edgeFanGauge (edgeFanLinearMap n (edgeFanLinearInverse n q.val.2)) =
    edgeFanLinearInverse n q.val.2 0 + edgeFanLinearInverse n q.val.2 1 at hg
  rw [edgeFanLinear_right_inv] at hg
  have h0 := q.property.1
  have h1 := q.property.2.1
  rw [hg] at h0 h1
  intro k
  fin_cases k
  · change 0 ≤ (1 - edgeFanLinearInverse n q.val.2 0 - edgeFanLinearInverse n q.val.2 1 + q.val.1) /
    2
    linarith
  · change 0 ≤ (1 - edgeFanLinearInverse n q.val.2 0 - edgeFanLinearInverse n q.val.2 1 - q.val.1) /
    2
    linarith
  · exact hv 0
  · exact hv 1

/-- The actual native tube pieces map into their exact open plane region. -/
def edgeTubePlaneMap (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) : edgeTubePlaneRegion δ l r
    :=
  ⟨edgeTubeCoordinates c δ l r x, edgeTubeCoordinates_mem c δ l r x⟩

/-- Every open plane-region point has an actual native original-simplex tube representative. -/
theorem edgeTubePlaneMap_surjective (c : Fin 2) (δ l r : ℝ) :
    Function.Surjective (edgeTubePlaneMap c δ l r) := by
  intro q
  obtain ⟨⟨n, v⟩, hfan⟩ := edgeFanPieceMap_surjective q.val.2
  change edgeFanLinearMap n v.val = q.val.2 at hfan
  have hv : ∀ k, 0 ≤ edgeFanLinearInverse n q.val.2 k := by
    intro k
    rw [← hfan, edgeFanLinear_left_inv]
    exact v.property k
  let s : edgeSectorRegion n := ⟨q.val, edgeTubePlaneRegion_sector_mem n δ l r q hv⟩
  let x := edgeSectorSimplex c n s
  let z := (edgeCycleStateSimplexHomeomorph c n).symm x
  have he : (faceStatePoint (edgeCycleState c n) z).2 = x :=
    (edgeCycleStateSimplexHomeomorph c n).apply_symm_apply x
  have hc : edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 = q.val := by
    rw [he]
    exact edgeSectorSimplex_coordinates c n s
  have hz : z ∈ edgeBaseTube δ l r := (edgeCycleStateCoordinates_mem_iff c n δ l r z).mp (by
    rw [hc]; exact q.property)
  exact ⟨⟨n, ⟨z, hz⟩⟩, Subtype.ext hc⟩

/-- The full native tube coordinate image is exactly its actual open plane region. -/
theorem range_edgeTubeCoordinates (c : Fin 2) (δ l r : ℝ) :
    Set.range (edgeTubeCoordinates c δ l r) = edgeTubePlaneRegion δ l r := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact edgeTubeCoordinates_mem c δ l r x
  · intro hq
    obtain ⟨x, hx⟩ := edgeTubePlaneMap_surjective c δ l r ⟨q, hq⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The actual native tube-to-plane-region projection is continuous. -/
theorem continuous_edgeTubePlaneMap (c : Fin 2) (δ l r : ℝ) :
    Continuous (edgeTubePlaneMap c δ l r) := (continuous_edgeTubeCoordinates c δ l r).subtype_mk _

/-- The unchanged original-kernel tube quotient projects onto the exact open plane region. -/
def edgeTubeQuotientPlaneMap (c : Fin 2) (δ l r : ℝ) (q : EdgeTubeQuotient c δ l r) :
    edgeTubePlaneRegion δ l r :=
  ⟨edgeTubeQuotientCoordinates c δ l r q, edgeTubeQuotientCoordinates_mem c δ l r q⟩

/-- The actual original-kernel tube quotient reaches every point of its exact open plane image. -/
theorem edgeTubeQuotientPlaneMap_surjective (c : Fin 2) (δ l r : ℝ) :
    Function.Surjective (edgeTubeQuotientPlaneMap c δ l r) := by
  intro q
  obtain ⟨x, hx⟩ := edgeTubePlaneMap_surjective c δ l r q
  exact ⟨Quotient.mk _ x, hx⟩

end TauCeti.FigureEight
