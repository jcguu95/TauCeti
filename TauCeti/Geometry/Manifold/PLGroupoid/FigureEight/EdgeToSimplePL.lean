/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeInverseBranches

/-!
# Genuine six-sector edge-to-body/face PL transitions

Every actual edge chart inverse is represented on six original affine fan
branches. The second original body or inherited-face chart evaluates the same
quotient representative by its original affine formula. The finite actual
sector cover proves PL on the true transition source.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The true transition from an original six-sector edge chart to a native body or face chart. -/
def nativeEdgeToSimple (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r) (j : NativeSimpleIndex) :
    OpenPartialHomeomorph NativeHalfSpace NativeHalfSpace :=
  (nativeInteriorChart (.edge c δ l r hl hr p)).symm.trans (nativeSimpleChart j)

/-- Every actual original edge-to-body/face chart transition is PL on its genuine model source. -/
theorem isPLOn_nativeEdgeToSimple (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r) (j : NativeSimpleIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeEdgeToSimple c δ l r hl hr p j ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeEdgeToSimple c δ l r hl hr p
        j).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  apply isPLOn_transition_of_affine_inverse_branches
    (nativeInteriorChart (.edge c δ l r hl hr p)) (nativeSimpleChart j)
    nativeEdgeInverseCell isConvexPolyhedron_nativeEdgeInverseCell _
    (fun n => (edgeCycleState c n).1) (nativeSectorWeightsAffine c) _
    (nativeSimpleForward j) (nativeSimpleChart_source_mk j)
  · rintro q ⟨r, _, rfl⟩
    exact nativeEdgeInverseCell_cover r.val
  · intro n q hq hc
    obtain ⟨z, hn, hx, hw⟩ := nativeEdgeChart_inverse_branch c δ l r hl hr p q hq n hc
    refine ⟨edgeCorePiece c δ l r hl hr z, ?_, hw.symm, hx⟩
    change (edgeCycleState c z.1).1 = (edgeCycleState c n).1
    rw [hn]

end TauCeti.FigureEight
