/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyFlatten
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.InteriorChartCover

/-!
# Genuine native interior chart images in the common half-space

Every actual body, inherited-face and six-sector edge chart is placed in the
same native model by the actual affine coordinate reordering. Strict normal
positivity is proved from the original coordinate bounds.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Every genuine signed native face target lies strictly above the common model boundary. -/
theorem faceTubePlaneRegion_height_pos (δ : ℝ)
    (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ faceTubePlaneRegion δ) : 0 < q.1 + 2 := by
  have hδ : δ < 3 / 4 := (hq.1 0).1.trans (hq.1 0).2
  have hn : |q.1| < δ := hq.2
  have hl := neg_abs_le q.1
  linarith

/-- The actual inherited-face chart into the same native half-space as the boundary. -/
def coreFaceModelHomeomorph (f : Fin 4) (δ : ℝ) :
    CoreFaceTube f δ ≃ₜ planeModelRegion (faceTubePlaneRegion δ) :=
  (coreFacePlaneHomeomorph f δ).trans
    (planeModelSubspaceHomeomorph _ (faceTubePlaneRegion_height_pos δ))

/-- Actual inherited-face chart values have strictly positive native model height. -/
theorem coreFaceModel_height_pos (f : Fin 4) (δ : ℝ)
    (q : CoreFaceTube f δ) : 0 < (coreFaceModelHomeomorph f δ q).val.val.2 :=
  planeModelRegion_height_pos _ (faceTubePlaneRegion_height_pos δ) _

/-- The actual edge longitudinal bound puts the genuine target strictly above the model boundary. -/
theorem edgeTubePlaneRegion_height_pos (δ l r : ℝ)
    (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ edgeTubePlaneRegion δ l r) : 0 < q.1 + 2 := by
  have hg : 0 ≤ edgeFanGauge q.2 :=
    (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hδ := lt_of_le_of_lt hg hq.2.2.1
  have hq0 := hq.1
  linarith

/-- The genuine six-sector native edge chart into the same three-dimensional half-space. -/
def coreEdgeModelHomeomorph (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) :
    CoreEdgeTube c δ l r ≃ₜ planeModelRegion (edgeTubePlaneRegion δ l r) :=
  (coreEdgePlaneHomeomorph c δ l r hl hr).trans
    (planeModelSubspaceHomeomorph _ (edgeTubePlaneRegion_height_pos δ l r))

/-- Genuine six-sector native edge chart values have strictly positive model height. -/
theorem coreEdgeModel_height_pos (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (q : CoreEdgeTube c δ l r) :
    0 < (coreEdgeModelHomeomorph c δ l r hl hr q).val.val.2 :=
  planeModelRegion_height_pos _ (edgeTubePlaneRegion_height_pos δ l r) _

end TauCeti.FigureEight
