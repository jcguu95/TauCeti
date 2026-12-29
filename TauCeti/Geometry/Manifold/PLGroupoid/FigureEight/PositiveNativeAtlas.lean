/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveBoundaryCharts

/-!
# Coherent positive PL compatibility of the complete actual native atlas

The actual original body, inherited-face, six-sector edge, and boundary charts
are adjusted only by the specified involutive tangential changes. Every true
chart transition has local finite affine decompositions with positive
determinants, including all original seams. Their sources, original quotient
carrier, dimension-three half-space model, and actual frontier are retained.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Boundary chart adjustment is the identity on each exact original rectangle chart. -/
theorem nativeOrientedChart_boundary (a d : Bool) :
    nativeOrientedChart (.inr (a, d)) = coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut
      d) := by
  simp [nativeOrientedChart, nativeChart, nativeOrientationHomeomorph]

/-- The exact transition between two actual adjusted original native charts. -/
def nativeOrientedTransition (i j : NativeChartIndex) : OpenPartialHomeomorph NativeHalfSpace
    NativeHalfSpace :=
  (nativeOrientedChart i).symm.trans (nativeOrientedChart j)

/-- Every true transition of the complete original adjusted atlas is positive PL in the actual
native real model. -/
theorem isPositivePLOn_nativeOrientedTransition (i j : NativeChartIndex) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeOrientedTransition i j ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeOrientedTransition i j).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  cases j with
  | inl j =>
    cases j with
    | body b p => exact isPositivePLOn_nativeOrientedTransition_to_simple i (.body b p)
    | face f δ p => exact isPositivePLOn_nativeOrientedTransition_to_simple i (.face f δ p)
    | edge c δ l r hl hr p => exact isPositivePLOn_nativeOrientedTransition_to_edge i c δ l r hl hr
      p
  | inr ad =>
    obtain ⟨a, d⟩ := ad
    dsimp only [nativeOrientedTransition]
    rw [nativeOrientedChart_boundary]
    exact isPositivePLOn_nativeOrientedToBoundary i a d

/-- Forgetting determinant certificates gives actual PL compatibility on the same original true
source. -/
theorem isPLOn_nativeOrientedTransition (i j : NativeChartIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeOrientedTransition i j ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeOrientedTransition i j).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) :=
  (isPositivePLOn_nativeOrientedTransition i j).isPLOn

/-- Each actual adjusted chart meets the model frontier at precisely the original truncation locus
on its true source. -/
theorem nativeOrientedChart_frontier_iff (i : NativeChartIndex) (q : CompactCore)
    (hq : q ∈ (nativeOrientedChart i).source) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (nativeOrientedChart i q) ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q ∈ TruncationLocus := by
  rw [nativeOrientedChart_source] at hq
  rw [TauCeti.modelWithCornersHalfSpace_mem_frontier_range_iff, nativeOrientedChart_apply,
    nativeOrientationHomeomorph_height, ← TauCeti.modelWithCornersHalfSpace_mem_frontier_range_iff]
  exact nativeChart_frontier_iff i q hq

end TauCeti.FigureEight
