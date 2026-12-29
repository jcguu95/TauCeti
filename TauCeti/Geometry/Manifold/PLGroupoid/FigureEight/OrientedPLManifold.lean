/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveNativeAtlas
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The actual native PL manifold with a coherent positive PL atlas

The covering adjusted atlas uses the same original compact-core quotient and
the actual dimension-three half-space model. Every transition has positive
local finite affine decompositions and both directions belong to the existing
PL structure groupoid. Its frontier is the original truncation locus. This
explicit PL orientation does not impose differentiability at PL corners.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The complete adjusted native covering atlas on the same original compact core. -/
@[instance_reducible] def nativeOrientedCoreChartedSpace : ChartedSpace NativeHalfSpace CompactCore
    where
  atlas := Set.range nativeOrientedChart
  chartAt q := nativeOrientedChart (nativeChartIndexAt q)
  mem_chart_source q := by
    rw [nativeOrientedChart_source]
    exact mem_nativeChart_source q
  chart_mem_atlas q := Set.mem_range_self (nativeChartIndexAt q)

/-- The exact original covering family is the atlas of the actual adjusted charted space. -/
theorem nativeOrientedCore_atlas :
    letI := nativeOrientedCoreChartedSpace
    atlas NativeHalfSpace CompactCore = Set.range nativeOrientedChart := rfl

/-- Every actual adjusted transition belongs to the genuine original PL structure groupoid. -/
theorem nativeOrientedTransition_mem_PLGroupoid (i j : NativeChartIndex) :
    nativeOrientedTransition i j ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeOrientedTransition i j, ?_⟩
  have he : (nativeOrientedTransition i j).symm = nativeOrientedTransition j i := by
    simp only [nativeOrientedTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeOrientedTransition i j).target = (nativeOrientedTransition j i).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeOrientedTransition j i

/-- The same original compact core with the adjusted covering atlas is a PL manifold in its actual
three-dimensional half-space model. -/
theorem nativeOrientedCoreHasGroupoid :
    letI := nativeOrientedCoreChartedSpace
    HasGroupoid CompactCore (TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let _ := nativeOrientedCoreChartedSpace
  constructor
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact nativeOrientedTransition_mem_PLGroupoid i j

/-- Every pair in the actual adjusted covering atlas has positive PL compatibility on precisely its
true model source. -/
theorem nativeOrientedAtlas_positive (e e' : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (he : e ∈ Set.range nativeOrientedChart) (he' : e' ∈ Set.range nativeOrientedChart) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ (e.symm.trans e') ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (e.symm.trans e').source ∩
        Set.range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  exact isPositivePLOn_nativeOrientedTransition i j

end TauCeti.FigureEight
