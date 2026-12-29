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
theorem originalEdgePoint_chart_cover (b : Bool) (i j : Fin 4)
    (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : ∀ k, k ∉ ({i, j} : Finset (Fin 4)) → x.weights k = 0) (hcut : x ∈ openCoreTetrahedron) :
    ∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalEdgeTube c δ
        l r := by
  have hs : ∑ k ∈ ({i, j} : Finset (Fin 4)), x.weights k = 1 := by
    rw [← x.total_of_fintype]
    exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hx k hk)
  have hij : i ≠ j := by
    intro h
    subst j
    simp only [Finset.pair_self, Finset.sum_singleton] at hs
    have hb := hcut i
    linarith
  have hsum : x.weights i + x.weights j = 1 := by simpa [hij] using hs
  have hi : 0 < x.weights i := by linarith [hcut j]
  have hj : 0 < x.weights j := by linarith [hcut i]
  obtain ⟨c, n, z, he, _, _, hz2, hz3⟩ := edgePoint_native_state b i j hij x hi hj hx
  have hzc : z ∈ openCoreTetrahedron := by
    intro k
    rw [← faceStatePoint_weights (edgeCycleState c n) z k, he]
    exact hcut _
  obtain ⟨δ, l, r, hδ0, hδ, hl, hr, ht⟩ := originalEdgeOrigin_chart_cover c n z hz2 hz3 hzc
  rw [he] at ht
  exact ⟨c, δ, l, r, hδ0, hδ, hl, hr, ht⟩

/-- Every native strict-cutoff point supported on two vertices has an actual original open edge
chart. -/
theorem originalSupportTwo_chart_cover (b : Bool) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hcut : x ∈ openCoreTetrahedron) (hx : x.weights.support.card = 2) :
    ∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalEdgeTube c δ
        l r := by
  obtain ⟨i, j, _, hs⟩ := Finset.card_eq_two.mp hx
  apply originalEdgePoint_chart_cover b i j x _ hcut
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
