/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreEdgeChart

/-!
# Genuine tube parameters around every native interior edge point

Positive original endpoint weights and zero transverse weights determine tube
parameters satisfying the strict compact-cutoff chart conditions. These are
actual neighborhoods in the original quotient and the same compact core.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every native ordered interior edge point admits valid compact-core edge-tube parameters. -/
theorem edgeOrigin_tube_parameters (z : Convexity.StdSimplex ℝ (Fin 4))
    (hz0 : 0 < z.weights 0) (hz1 : 0 < z.weights 1)
    (hz2 : z.weights 2 = 0) (hz3 : z.weights 3 = 0) (hz : z ∈ openCoreTetrahedron) :
    ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧ z ∈ edgeBaseTube δ l r := by
  have hs : z.weights 0 + z.weights 1 + z.weights 2 + z.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using z.total_of_fintype
  have h0 := hz 0
  have h1 := hz 1
  have hm : 0 < min (z.weights 0) (z.weights 1) := lt_min hz0 hz1
  have hm0 := min_le_left (z.weights 0) (z.weights 1)
  have hm1 := min_le_right (z.weights 0) (z.weights 1)
  have hu0 : -(1 / 2) < z.weights 0 - z.weights 1 := by linarith
  have hu1 : z.weights 0 - z.weights 1 < 1 / 2 := by linarith
  refine ⟨min (z.weights 0) (z.weights 1) / 2,
    (z.weights 0 - z.weights 1 - 1 / 2) / 2,
    (z.weights 0 - z.weights 1 + 1 / 2) / 2, ?_⟩
  change 0 < _ ∧ _ < 3 / 4 ∧ -(1 / 2) < _ ∧ _ < 1 / 2 ∧
    _ < z.weights 0 ∧ _ < z.weights 1 ∧ z.weights 2 + z.weights 3 < _ ∧
    _ < z.weights 0 - z.weights 1 ∧ z.weights 0 - z.weights 1 < _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Every actual native cycle origin lies in a valid original open chart strictly inside the core cutoff. -/
theorem originalEdgeOrigin_chart_cover (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (hz0 : 0 < z.weights 0) (hz1 : 0 < z.weights 1)
    (hz2 : z.weights 2 = 0) (hz3 : z.weights 3 = 0) (hz : z ∈ openCoreTetrahedron) :
    ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (edgeCycleState c n) z)
        ∈ OriginalEdgeTube c δ l r := by
  obtain ⟨δ, l, r, hδ0, hδ, hl, hr, ht⟩ := edgeOrigin_tube_parameters z hz0 hz1 hz2 hz3 hz
  exact ⟨δ, l, r, hδ0, hδ, hl, hr, ⟨⟨n, ⟨z, ht⟩⟩, rfl⟩⟩

end TauCeti.FigureEight
