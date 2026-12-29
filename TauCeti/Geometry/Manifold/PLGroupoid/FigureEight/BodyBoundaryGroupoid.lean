/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyToBoundaryPL
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Actual native body and boundary compatibility

Both directions of every mixed body/boundary transition are PL in the same
original dimension-three half-space model. This is genuine compatibility of
the supplied body and boundary charts; face and six-sector edge charts remain
separate requirements for the full native atlas.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every actual native boundary-to-body transition belongs to the original PL structure groupoid.
-/
theorem nativeBoundaryToBody_mem_PLGroupoid (a d b : Bool) (p : CoreBody b) :
    nativeBoundaryToBody a d b p ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeBoundaryToBody a d b p, ?_⟩
  have he : (nativeBoundaryToBody a d b p).symm = nativeBodyToBoundary b p a d := by
    simp only [nativeBoundaryToBody, nativeBodyToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeBoundaryToBody a d b p).target = (nativeBodyToBoundary b p a d).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeBodyToBoundary b p a d

/-- Every actual native body-to-boundary transition belongs to the original PL structure groupoid.
-/
theorem nativeBodyToBoundary_mem_PLGroupoid (b : Bool) (p : CoreBody b) (a d : Bool) :
    nativeBodyToBoundary b p a d ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) :=
      by
  have he : nativeBodyToBoundary b p a d = (nativeBoundaryToBody a d b p).symm := by
    simp only [nativeBoundaryToBody, nativeBodyToBoundary,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  rw [he]
  exact (TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))).symm
    (nativeBoundaryToBody_mem_PLGroupoid a d b p)

end TauCeti.FigureEight
