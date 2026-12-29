/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusLocalCharts

/-!
# Four genuine local charts cover the same native boundary torus

The two cuts in each actual additive circle are distinct. Selecting either cut
in each factor gives four open rectangular charts covering the native torus
and hence the original eight-triangle quotient link.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The two fixed horizontal quotient cuts of the original developed torus. -/
def torusHorizontalCut (b : Bool) : ℝ := if b then 1 / 2 else 0

/-- The two fixed vertical quotient cuts of the original developed torus. -/
def torusVerticalCut (b : Bool) : ℝ := if b then 2 else 0

private theorem circle_zero_ne_half (p : ℝ) [hp : Fact (0 < p)] :
    (0 : AddCircle p) ≠ ((p / 2 : ℝ) : AddCircle p) := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (0 + p) := ⟨le_rfl, by linarith [hp.out]⟩
  have hh : p / 2 ∈ Set.Ico 0 (0 + p) := ⟨by linarith [hp.out], by linarith [hp.out]⟩
  have hc := AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hh
  have hn : (0 : ℝ) ≠ p / 2 := by linarith [hp.out]
  simpa using mt hc.mp hn

/-- The actual original native torus is covered by its four fixed-cut rectangular charts. -/
theorem torusLocalChart_cover (q : BoundaryTorus) :
    ∃ i j : Bool, q ∈ (torusLocalChart (torusHorizontalCut i) (torusVerticalCut j)).source := by
  have hi : ∃ i : Bool, q.1 ≠ (torusHorizontalCut i : AddCircle (1 : ℝ)) := by
    by_cases h : q.1 = 0
    · refine ⟨true, ?_⟩
      simpa [h, torusHorizontalCut] using circle_zero_ne_half 1
    · exact ⟨false, by simpa [torusHorizontalCut] using h⟩
  have hj : ∃ j : Bool, q.2 ≠ (torusVerticalCut j : AddCircle (4 : ℝ)) := by
    let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    by_cases h : q.2 = 0
    · refine ⟨true, ?_⟩
      have hn := circle_zero_ne_half 4
      norm_num at hn
      simpa [h, torusVerticalCut] using hn
    · exact ⟨false, by simpa [torusVerticalCut] using h⟩
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  exact ⟨i, j, by rw [torusLocalChart_source]; exact ⟨hi, hj⟩⟩

/-- The original eight-triangle link is covered by the same four genuine native torus charts. -/
theorem boundaryLinkLocalChart_cover (q : BoundaryLink) :
    ∃ i j : Bool, q ∈ BoundaryLinkChartSource (torusHorizontalCut i) (torusVerticalCut j) :=
  torusLocalChart_cover (boundaryLinkTorusHomeomorph q)

end TauCeti.FigureEight
