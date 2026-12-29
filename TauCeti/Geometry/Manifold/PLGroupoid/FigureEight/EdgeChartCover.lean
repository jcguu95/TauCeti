/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgePointStates

/-!
# Actual compact-core edge chart coverage

Every native strict-cutoff simplex point with two supported vertices has a
chart from one of the actual two six-sector edge cycles. The chart source is
open in the same compact core and its coordinates retain the original quotient.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every actual strict-cutoff physical-edge point lies in a valid native original edge chart. -/
theorem originalEdgePoint_chart_cover (b : Bool) (i j : Fin 4) (hij : i ≠ j)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (hi : 0 < x.weights i) (hj : 0 < x.weights j)
    (hx : ∀ k, k ∉ ({i, j} : Finset (Fin 4)) → x.weights k = 0) (hcut : x ∈ openCoreTetrahedron) :
    ∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalEdgeTube c δ
        l r := by
  obtain ⟨c, n, z, he, hz0, hz1, hz2, hz3⟩ := edgePoint_native_state b i j hij x hi hj hx
  have hzc : z ∈ openCoreTetrahedron := by
    intro k
    rw [← faceStatePoint_weights (edgeCycleState c n) z k, he]
    exact hcut _
  obtain ⟨δ, l, r, hδ0, hδ, hl, hr, ht⟩ := originalEdgeOrigin_chart_cover c n z hz0 hz1 hz2 hz3 hzc
  rw [he] at ht
  exact ⟨c, δ, l, r, hδ0, hδ, hl, hr, ht⟩

/-- Every native strict-cutoff point supported on two vertices has an actual original open edge
chart. -/
theorem originalSupportTwo_chart_cover (b : Bool) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hcut : x ∈ openCoreTetrahedron) (hx : x.weights.support.card = 2) :
    ∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalEdgeTube c δ
        l r := by
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hx
  have hi : i ∈ x.weights.support := by rw [hs]; simp
  have hj : j ∈ x.weights.support := by rw [hs]; simp
  have hxi : 0 < x.weights i := lt_of_le_of_ne (x.weights_nonneg i) (Finsupp.mem_support_iff.mp
    hi).symm
  have hxj : 0 < x.weights j := lt_of_le_of_ne (x.weights_nonneg j) (Finsupp.mem_support_iff.mp
    hj).symm
  apply originalEdgePoint_chart_cover b i j hij x hxi hxj _ hcut
  intro k hk
  have hks : k ∉ x.weights.support := by rw [hs]; exact hk
  simpa only [Finsupp.mem_support_iff, not_not] using hks

/-- Every native strict compact-core edge representative is covered by an actual open core plane
chart. -/
theorem coreSupportTwo_chart_cover (x : Pieces) (hcut : x.2.val ∈ openCoreTetrahedron)
    (hx : x.2.val.weights.support.card = 2) :
    ∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreEdgeTube c δ l r := by
  obtain ⟨c, δ, l, r, hδ0, hδ, hl, hr, ht⟩ := originalSupportTwo_chart_cover x.1 x.2.val hcut hx
  exact ⟨c, δ, l, r, hδ0, hδ, hl, hr, ht⟩

end TauCeti.FigureEight
