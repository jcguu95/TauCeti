/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.InteriorNativeCharts
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# A covering atlas of actual native compact-core charts

The atlas is the full family of original body, face and six-sector edge charts,
together with the four genuine rectangular boundary charts. Every chart uses
the same three-dimensional half-space model. Piecewise affine compatibility
and coherent orientation remain separate requirements.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual full native chart family, including the four original boundary rectangles. -/
abbrev NativeChartIndex := NativeInteriorIndex ⊕ (Bool × Bool)

/-- The actual native chart represented by its original interior or boundary index. -/
def nativeChart : NativeChartIndex → OpenPartialHomeomorph CompactCore NativeHalfSpace
  | .inl i => nativeInteriorChart i
  | .inr (i, j) => coreBoundaryChart (torusHorizontalCut i) (torusVerticalCut j)

/-- The full family of actual native charts covers the same original compact core. -/
theorem nativeChart_cover (q : CompactCore) : ∃ i : NativeChartIndex, q ∈ (nativeChart i).source :=
    by
  by_cases hq : q ∈ TruncationLocus
  · obtain ⟨i, j, hij⟩ := truncation_boundaryChart_cover q hq
    exact ⟨.inr (i, j), hij⟩
  · obtain ⟨i, hi⟩ := nativeInteriorChart_cover q hq
    exact ⟨.inl i, hi⟩

/-- A preferred original native chart index whose actual source contains the point. -/
def nativeChartIndexAt (q : CompactCore) : NativeChartIndex := Classical.choose (nativeChart_cover
    q)

/-- Every preferred actual native chart is defined at its original compact-core point. -/
theorem mem_nativeChart_source (q : CompactCore) : q ∈ (nativeChart (nativeChartIndexAt q)).source
    :=
  Classical.choose_spec (nativeChart_cover q)

/-- The full covering native atlas retains every supplied original chart. -/
instance nativeCoreChartedSpace : ChartedSpace NativeHalfSpace CompactCore where
  atlas := range nativeChart
  chartAt q := nativeChart (nativeChartIndexAt q)
  mem_chart_source := mem_nativeChart_source
  chart_mem_atlas q := mem_range_self (nativeChartIndexAt q)

/-- Membership in the actual native atlas is precisely membership in the original chart family. -/
theorem nativeCore_atlas : atlas NativeHalfSpace CompactCore = range nativeChart := rfl

/-- The actual preferred native chart is one of the original supplied charts. -/
theorem nativeCore_chartAt (q : CompactCore) : chartAt NativeHalfSpace q = nativeChart
    (nativeChartIndexAt q) := rfl

/-- Every actual original native chart meets the model frontier precisely at truncation points on
its source. -/
theorem nativeChart_frontier_iff (i : NativeChartIndex) (q : CompactCore) (hq : q ∈ (nativeChart
    i).source) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (nativeChart i q) ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q ∈ TruncationLocus := by
  cases i with
  | inl i =>
    change TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (nativeInteriorChart i q) ∈ _ ↔ _
    rw [TauCeti.modelWithCornersHalfSpace_mem_frontier_range_iff]
    have hp := nativeInteriorChart_height_pos i q hq
    have hn := nativeInteriorChart_not_mem_Truncation i q hq
    constructor
    · intro he; exact False.elim (ne_of_gt hp he)
    · intro ht; exact False.elim (hn ht)
  | inr ij =>
    obtain ⟨i, j⟩ := ij
    change q ∈ (coreBoundaryChart (torusHorizontalCut i) (torusVerticalCut j)).source at hq
    rw [coreBoundaryChart_source] at hq
    exact coreBoundaryChart_frontier_iff _ _ q hq

/-- Every real native atlas chart has the correct original model frontier on its actual source. -/
theorem nativeAtlas_frontier_iff (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (he : e ∈ atlas NativeHalfSpace CompactCore) (q : CompactCore) (hq : q ∈ e.source) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (e q) ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q ∈ TruncationLocus := by
  obtain ⟨i, rfl⟩ := he
  exact nativeChart_frontier_iff i q hq

end TauCeti.FigureEight
