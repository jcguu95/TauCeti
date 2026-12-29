/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.SimpleChartBranches

/-!
# Genuine body and inherited-face PL transitions

The actual native chart transitions retain their original compact-core source
and half-space model. Original affine inverse branches and original forward
representatives establish PL compatibility at every inherited face seam.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The transition between two of the existing original body or face charts. -/
def nativeSimpleTransition (j j' : NativeSimpleIndex) : OpenPartialHomeomorph NativeHalfSpace
    NativeHalfSpace :=
  (nativeSimpleChart j).symm.trans (nativeSimpleChart j')

/-- Every actual body/face transition is PL on its true real model source. -/
theorem isPLOn_nativeSimpleTransition (j j' : NativeSimpleIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeSimpleTransition j j' ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeSimpleTransition j j').source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  apply isPLOn_transition_of_affine_inverse_branches (nativeSimpleChart j) (nativeSimpleChart j')
    (nativeSimpleCell j) (isConvexPolyhedron_nativeSimpleCell j) _
    (nativeSimpleBranchBool j) (nativeSimpleWeights j) (nativeSimpleChart_inverse_branch j)
    (nativeSimpleForward j') (nativeSimpleChart_source_mk j')
  rintro q ⟨r, _, rfl⟩
  exact nativeSimpleCell_cover j r.val

/-- The genuine transition from an existing native boundary rectangle to an original body or face
chart. -/
def nativeBoundaryToSimple (a d : Bool) (j : NativeSimpleIndex) : OpenPartialHomeomorph
    NativeHalfSpace NativeHalfSpace :=
  (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm.trans (nativeSimpleChart j)

/-- Every actual boundary-to-body/face transition is PL on its true real model source. -/
theorem isPLOn_nativeBoundaryToSimple (a d : Bool) (j : NativeSimpleIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBoundaryToSimple a d j ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBoundaryToSimple a d j).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let C : (Bool × Fin 4 × Bool × Bool) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2
  let W : (Bool × Fin 4 × Bool × Bool) → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)) := fun k =>
    boundarySectorWeightsAffine k.1 k.2.1 (nativeBoundaryPeriod k.2.2.1) (nativeBoundaryPeriod
      k.2.2.2)
  apply isPLOn_transition_of_affine_inverse_branches
    (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)) (nativeSimpleChart j)
    C (fun k => isConvexPolyhedron_boundaryInverseCell _ _ _ _) _ (fun k => k.1) W _
    (nativeSimpleForward j) (nativeSimpleChart_source_mk j)
  · rintro r ⟨q, hq, rfl⟩
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d q hq
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩
  · intro k q hq hc
    obtain ⟨b, i, n, m⟩ := k
    let x := boundaryInversePiece b i n m ⟨q.val, hc⟩
    exact ⟨x, rfl, rfl, (coreBoundaryChart_inverse_branch a d b i n m q hq hc).symm⟩

end TauCeti.FigureEight
