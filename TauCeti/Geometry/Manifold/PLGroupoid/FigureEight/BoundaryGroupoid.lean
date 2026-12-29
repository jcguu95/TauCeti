/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryTransitionPL
public import TauCeti.Geometry.Manifold.PLGroupoid.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Actual native boundary transitions in the PL groupoid

Both directions of every transition between the four original boundary charts
are PL in the actual native three-dimensional half-space model. This proves
compatibility of the boundary charts; the full native atlas also requires the
original body, face, and edge transitions and coherent orientation.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every genuine original boundary-chart transition belongs to the actual native PL structure
groupoid. -/
theorem nativeBoundaryTransition_mem_PLGroupoid (a d a' d' : Bool) :
    nativeBoundaryTransition a d a' d' ∈ TauCeti.PLGroupoid (TauCeti.modelWithCornersHalfSpace (ℝ ×
      ℝ)) := by
  rw [TauCeti.mem_PLGroupoid_iff]
  refine ⟨isPLOn_nativeBoundaryTransition a d a' d', ?_⟩
  have he : (nativeBoundaryTransition a d a' d').symm = nativeBoundaryTransition a' d' a d := by
    simp only [nativeBoundaryTransition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  have hs : (nativeBoundaryTransition a d a' d').target = (nativeBoundaryTransition a' d' a
    d).source := by
    rw [← he]
    rfl
  rw [he, hs]
  exact isPLOn_nativeBoundaryTransition a' d' a d

end TauCeti.FigureEight
