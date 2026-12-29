/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeAtlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Actual model boundary and interior of the native compact core

The full supplied atlas has the correct frontier on every actual chart source.
Its preferred-chart boundary is therefore precisely the original truncation
locus, and its interior is the same strict native core. The existing original
quotient comparison then identifies this actual interior with the prescribed
untruncated face quotient minus its unique ideal vertex. This identification
alone does not assert PL compatibility or a coherent orientation.
-/

@[expose] public noncomputable section

open Topology Set
open scoped Manifold

namespace TauCeti.FigureEight

/-- The actual preferred-chart model boundary is exactly the original truncation boundary. -/
theorem nativeCore_isBoundaryPoint_iff (q : CompactCore) :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).IsBoundaryPoint q ↔ q ∈ TruncationLocus := by
  simpa only [ModelWithCorners.IsBoundaryPoint, extChartAt_coe, Function.comp_apply,
    nativeCore_chartAt] using nativeChart_frontier_iff (nativeChartIndexAt q) q
      (mem_nativeChart_source q)

/-- The actual preferred-chart model interior is exactly the strict native compact core. -/
theorem nativeCore_isInteriorPoint_iff (q : CompactCore) :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).IsInteriorPoint q ↔ q ∉ TruncationLocus := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, nativeCore_isBoundaryPoint_iff]

/-- The actual native model boundary retains the original truncation subspace. -/
theorem nativeCore_boundary : (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).boundary CompactCore =
    TruncationLocus := by
  ext q
  exact nativeCore_isBoundaryPoint_iff q

/-- The actual native model interior retains the same strict compact-core subspace. -/
theorem nativeCore_interior : (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).interior CompactCore =
    {q | q ∉ TruncationLocus} := by
  ext q
  exact nativeCore_isInteriorPoint_iff q

/-- The actual model boundary is homeomorphic to the same eight-triangle native torus. -/
def nativeCoreBoundaryTorusHomeomorph :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).boundary CompactCore ≃ₜ BoundaryTorus :=
  (Homeomorph.setCongr nativeCore_boundary).trans truncationTorusHomeomorph

/-- The actual model interior is the same native strict core, retaining its original topology. -/
def nativeCoreInteriorHomeomorph :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).interior CompactCore ≃ₜ CoreWithoutTruncation :=
  Homeomorph.setCongr nativeCore_interior

/-- The actual native manifold interior uses precisely the original deleted-ideal-vertex face
quotient. -/
def nativeCoreInteriorDeletedHomeomorph :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).interior CompactCore ≃ₜ OriginalDeletedQuotient :=
  nativeCoreInteriorHomeomorph.trans coreWithoutTruncationHomeomorph

/-- The actual native model interior is open in the original compact-core quotient topology. -/
theorem isOpen_nativeCore_interior : IsOpen ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).interior
    CompactCore) := by
  rw [nativeCore_interior]
  exact isOpen_coreWithoutTruncation

/-- The actual native model boundary is closed in the original compact-core quotient topology. -/
theorem isClosed_nativeCore_boundary : IsClosed ((TauCeti.modelWithCornersHalfSpace (ℝ ×
    ℝ)).boundary CompactCore) := by
  rw [nativeCore_boundary]
  rw [← range_boundaryLinkInclusion]
  exact isClosedEmbedding_boundaryLinkInclusion.isClosed_range

end TauCeti.FigureEight
