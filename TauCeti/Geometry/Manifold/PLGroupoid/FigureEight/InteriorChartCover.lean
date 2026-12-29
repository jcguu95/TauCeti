/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceChartCover
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeChartCover

/-!
# Actual open plane chart coverage of the native strict compact core

Every point outside the actual truncation locus is covered by a genuine body,
inherited-face, or six-sector edge chart. This topological coverage does not
assert the piecewise affine transitions or the manifold boundary atlas.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Membership in one of the genuine open plane chart sources of the same native core. -/
def HasNativeInteriorChart (q : CompactCore) : Prop :=
  (∃ b : Bool, q ∈ CoreBody b) ∨
  (∃ f : Fin 4, ∃ δ : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ q ∈ CoreFaceTube f δ) ∨
  (∃ c : Fin 2, ∃ δ l r : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ -(1 / 2) < l ∧ r < 1 / 2 ∧
    q ∈ CoreEdgeTube c δ l r)

/-- Every actual strict-cutoff native representative lies in one of its genuine open plane charts.
-/
theorem strictRepresentative_chart_cover (x : Pieces) (hcut : x.2.val ∈ openCoreTetrahedron) :
    HasNativeInteriorChart (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x) := by
  have hlo := truncatedTetrahedron_support_two_le x.2
  have hhi : x.2.val.weights.support.card ≤ 4 := by
    have h := Finset.card_le_card (Finset.subset_univ x.2.val.weights.support)
    simpa using h
  have hc : x.2.val.weights.support.card = 2 ∨ x.2.val.weights.support.card = 3 ∨
      x.2.val.weights.support.card = 4 := by omega
  rcases hc with hc | hc | hc
  · exact Or.inr (Or.inr (coreSupportTwo_chart_cover x hcut hc))
  · exact Or.inr (Or.inl (coreSupportThree_chart_cover x hcut hc))
  · exact Or.inl ⟨x.1, coreSupportFour_chart_cover x hcut hc⟩

/-- Every point of the actual strict native compact core has a genuine open body, face, or edge
plane chart. -/
theorem coreWithoutTruncation_chart_cover (q : CompactCore) (hq : q ∉ TruncationLocus) :
    HasNativeInteriorChart q := by
  revert hq
  refine Quotient.inductionOn q ?_
  intro x hx
  exact strictRepresentative_chart_cover x ((quotient_mk_not_mem_TruncationLocus_iff x).mp hx)

end TauCeti.FigureEight
