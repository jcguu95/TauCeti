/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.SimpleToBoundaryPL
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Actual native body/face and boundary compatibility

Both directions of every mixed body/face/boundary transition are PL in the same
original dimension-three half-space model. This is genuine compatibility of
the supplied body/face and boundary charts; face and six-sector edge charts remain
separate requirements for the full native atlas.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every genuine original body/face-chart transition belongs to the actual native PL structure
groupoid. -/
theorem nativeSimpleTransition_mem_PLGroupoid (j j' : NativeSimpleIndex) :
    nativeSimpleTransition j j' ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeSimpleTransition j j', ?_⟩
  have he : (nativeSimpleTransition j j').symm = nativeSimpleTransition j' j := by
    simp only [nativeSimpleTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeSimpleTransition j j').target = (nativeSimpleTransition j' j).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeSimpleTransition j' j

/-- Every actual native boundary-to-body/face transition belongs to the original PL structure
groupoid. -/
theorem nativeBoundaryToSimple_mem_PLGroupoid (a d : Bool) (j : NativeSimpleIndex) :
    nativeBoundaryToSimple a d j ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeBoundaryToSimple a d j, ?_⟩
  have he : (nativeBoundaryToSimple a d j).symm = nativeSimpleToBoundary j a d := by
    simp only [nativeBoundaryToSimple, nativeSimpleToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeBoundaryToSimple a d j).target = (nativeSimpleToBoundary j a d).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeSimpleToBoundary j a d

/-- Every actual native body/face-to-boundary transition belongs to the original PL structure
groupoid. -/
theorem nativeSimpleToBoundary_mem_PLGroupoid (j : NativeSimpleIndex) (a d : Bool) :
    nativeSimpleToBoundary j a d ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  have he : nativeSimpleToBoundary j a d = (nativeBoundaryToSimple a d j).symm := by
    simp only [nativeBoundaryToSimple, nativeSimpleToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  rw [he]
  exact (TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))).symm
    (nativeBoundaryToSimple_mem_PLGroupoid a d j)

end TauCeti.FigureEight
