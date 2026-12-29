/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeInteriorTransitions

/-!
# Genuine native interior-to-boundary PL transitions

The original finite inverse and maximum-weight polyhedra give the true high vertex on the
actual transition source. The original affine inverse weights therefore
feed the genuine PL boundary-sector formula at the same quotient point.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an original native interior chart to a boundary rectangle. -/
def nativeInteriorToBoundary (j : NativeInteriorIndex) (a d : Bool) : OpenPartialHomeomorph
    NativeHalfSpace NativeHalfSpace :=
  (nativeInteriorChart j).symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))

/-- Every actual native interior-to-boundary transition is PL on its genuine real model source. -/
theorem isPLOn_nativeInteriorToBoundary (j : NativeInteriorIndex) (a d : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeInteriorToBoundary j a d ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeInteriorToBoundary j a d).source
        ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  exact isPLOn_transition_to_boundary_of_affine_inverse_branches (nativeInteriorChart j)
    (nativeInteriorCell j) (isConvexPolyhedron_nativeInteriorCell j)
    (fun q _ => nativeInteriorCell_cover j q.val) (nativeInteriorBranchBool j)
    (nativeInteriorWeights j) (nativeInteriorChart_inverse_branch j) a d

end TauCeti.FigureEight
