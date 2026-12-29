/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryTransitionPL
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.SimpleChartTransitions

/-!
# Genuine native body/face-to-boundary PL transitions

The original finite inverse and maximum-weight polyhedra give the true high vertex on the
actual transition source. The original affine inverse weights therefore
feed the genuine PL boundary-sector formula at the same quotient point.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an original native body or inherited-face chart to a boundary
rectangle. -/
def nativeSimpleToBoundary (j : NativeSimpleIndex) (a d : Bool) : OpenPartialHomeomorph
    NativeHalfSpace NativeHalfSpace :=
  (nativeSimpleChart j).symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))

/-- Every actual native body/face-to-boundary transition is PL on its genuine real model source. -/
theorem isPLOn_nativeSimpleToBoundary (j : NativeSimpleIndex) (a d : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeSimpleToBoundary j a d ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeSimpleToBoundary j a d).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  exact isPLOn_transition_to_boundary_of_affine_inverse_branches (nativeSimpleChart j)
    (nativeSimpleCell j) (isConvexPolyhedron_nativeSimpleCell j)
    (fun q _ => nativeSimpleCell_cover j q.val) (nativeSimpleBranchBool j)
    (nativeSimpleWeights j) (nativeSimpleChart_inverse_branch j) a d

end TauCeti.FigureEight
