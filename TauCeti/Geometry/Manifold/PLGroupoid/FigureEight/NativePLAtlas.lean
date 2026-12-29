/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeInteriorToBoundaryPL
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryGroupoid
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The complete original native PL atlas

Both directions of every mixed interior/boundary transition are PL in the same
original dimension-three half-space model. This is genuine compatibility of
all supplied original body, inherited-face, six-sector edge, and boundary charts.
Coherent PL orientation remains a separate requirement for the full task.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every genuine original interior-chart transition belongs to the actual native PL structure
groupoid. -/
theorem nativeInteriorTransition_mem_PLGroupoid (j j' : NativeInteriorIndex) :
    nativeInteriorTransition j j' ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))
      := by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeInteriorTransition j j', ?_⟩
  have he : (nativeInteriorTransition j j').symm = nativeInteriorTransition j' j := by
    simp only [nativeInteriorTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeInteriorTransition j j').target = (nativeInteriorTransition j' j).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeInteriorTransition j' j

/-- Every actual native boundary-to-interior transition belongs to the original PL structure
groupoid. -/
theorem nativeBoundaryToInterior_mem_PLGroupoid (a d : Bool) (j : NativeInteriorIndex) :
    nativeBoundaryToInterior a d j ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))
      := by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeBoundaryToInterior a d j, ?_⟩
  have he : (nativeBoundaryToInterior a d j).symm = nativeInteriorToBoundary j a d := by
    simp only [nativeBoundaryToInterior, nativeInteriorToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeBoundaryToInterior a d j).target = (nativeInteriorToBoundary j a d).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeInteriorToBoundary j a d

/-- Every actual native interior-to-boundary transition belongs to the original PL structure
groupoid. -/
theorem nativeInteriorToBoundary_mem_PLGroupoid (j : NativeInteriorIndex) (a d : Bool) :
    nativeInteriorToBoundary j a d ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))
      := by
  have he : nativeInteriorToBoundary j a d = (nativeBoundaryToInterior a d j).symm := by
    simp only [nativeBoundaryToInterior, nativeInteriorToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  rw [he]
  exact (TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))).symm
    (nativeBoundaryToInterior_mem_PLGroupoid a d j)

/-- Every transition between the complete original native chart family belongs to the actual PL
groupoid. -/
theorem nativeChartTransition_mem_PLGroupoid (i j : NativeChartIndex) :
    (nativeChart i).symm.trans (nativeChart j) ∈
      TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact nativeInteriorTransition_mem_PLGroupoid i j
    | inr ab => exact nativeInteriorToBoundary_mem_PLGroupoid i ab.1 ab.2
  | inr ab =>
    cases j with
    | inl j => exact nativeBoundaryToInterior_mem_PLGroupoid ab.1 ab.2 j
    | inr cd => exact nativeBoundaryTransition_mem_PLGroupoid ab.1 ab.2 cd.1 cd.2

/-- The complete original compact-core atlas is a PL manifold in the actual three-dimensional
half-space model. -/
instance nativeCoreHasGroupoid : HasGroupoid CompactCore
    (TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  constructor
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact nativeChartTransition_mem_PLGroupoid i j

end TauCeti.FigureEight
