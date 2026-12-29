/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundarySourceCriterion

/-!
# Original affine inverse branches of the actual boundary charts

On an original inverse-weight polyhedron inside the actual target, the
reconstructed truncated simplex is in the actual source and represents the
same quotient inverse chart point. The proof uses the genuine target rectangle
and the original torus periods, not an assumed inverse parametrization.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- An actual scaled target point unscales to the genuine original rectangle and inward-height
interval. -/
theorem boundaryScaledRegion_symm_mem (a d : ℝ) (q : NativeHalfSpace)
    (hq : q ∈ boundaryScaledRegion a d) : boundaryScaleHomeomorph.symm q ∈ boundaryModelRegion a d
      := by
  obtain ⟨r, hr, rfl⟩ := hq
  simpa only [Homeomorph.symm_apply_apply] using hr

/-- The actual scaled native target has inward height strictly below one quarter. -/
theorem boundaryScaledRegion_height_lt (a d : ℝ) (q : NativeHalfSpace)
    (hq : q ∈ boundaryScaledRegion a d) : q.val.2 < 1 / 4 :=
  (boundaryScaledRegion_symm_mem a d q hq).1

/-- Original normalized development on an affine inverse branch returns the exact actual unscaled
target lift after its native period shift. -/
theorem boundaryInverseBranch_period (b : Bool) (i : Fin 4) (n m : ℤ) (q : NativeHalfSpace) :
    torusPeriodAffine n m (boundaryNormalizedPlane b i (boundarySectorWeightsAffine b i n m q.val))
      =
      (boundaryScaleHomeomorph.symm q).val.1 := by
  have he := boundarySectorWeightsAffine_coordinates b i n m q.val
  rw [boundaryWeightCoordinatesCLM_apply, boundaryRecoveryCoordinatesAffine_apply] at he
  have h0 := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.1.1) he
  have h1 := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.1.2) he
  have hi := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.2) he
  dsimp only at h0 h1 hi
  have hn : 1 + 4 * q.val.2 ≠ 0 := (boundaryScale_pos q).ne'
  rw [torusPeriodAffine_apply]
  change (boundaryDevelopmentCLM b i 0 (boundarySectorWeightsAffine b i n m q.val) /
      (4 * (1 - boundarySectorWeightsAffine b i n m q.val i)) + n,
    boundaryDevelopmentCLM b i 1 (boundarySectorWeightsAffine b i n m q.val) /
      (4 * (1 - boundarySectorWeightsAffine b i n m q.val i)) + 4 * m) =
      (q.val.1.1 / (1 + 4 * q.val.2), q.val.1.2 / (1 + 4 * q.val.2))
  rw [h0, h1, hi]
  have hd : 4 * (1 - (3 / 4 - q.val.2)) = 1 + 4 * q.val.2 := by ring
  rw [hd]
  apply Prod.ext <;> dsimp only <;> field_simp [hn] <;> ring

/-- The actual inverse-weight branch reconstructs a native original compact piece. -/
def boundaryInversePiece (b : Bool) (i : Fin 4) (n m : Bool) (q : boundaryInverseCell b i n m) :
    Pieces :=
  (b, ⟨boundaryInverseSimplex b i n m q, boundaryInverseSimplex_mem b i n m q⟩)

/-- Every original inverse piece on the true native boundary target has its specified original high
vertex. -/
theorem boundaryInversePiece_high (a d b : Bool) (i : Fin 4) (n m : Bool) (q : NativeHalfSpace)
    (hq : q ∈ (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).target)
    (hc : q.val ∈ boundaryInverseCell b i n m) :
    1 / 2 < (boundaryInversePiece b i n m ⟨q.val, hc⟩).2.val.weights i := by
  change 1 / 2 < boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
    q.val i
  rw [boundarySectorWeightsAffine_vertex]
  have hqt : q ∈ boundaryScaledRegion (torusHorizontalCut a) (torusVerticalCut d) := by
    rwa [coreBoundaryChart_target] at hq
  linarith [boundaryScaledRegion_height_lt (torusHorizontalCut a) (torusVerticalCut d) q hqt]

/-- Every affine inverse branch in the actual target is a genuine original representative of the
actual inverse chart. -/
theorem coreBoundaryChart_inverse_branch (a d b : Bool) (i : Fin 4) (n m : Bool) (q :
    NativeHalfSpace)
    (hq : q ∈ (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).target)
    (hc : q.val ∈ boundaryInverseCell b i n m) :
    (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm q =
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (boundaryInversePiece b i n m ⟨q.val,
        hc⟩) := by
  let x := boundaryInversePiece b i n m ⟨q.val, hc⟩
  have hx : (x.2.val.weights : Fin 4 → ℝ) =
      boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q.val := rfl
  have hqt : q ∈ boundaryScaledRegion (torusHorizontalCut a) (torusVerticalCut d) := by
    rwa [coreBoundaryChart_target] at hq
  have hi : 1 / 2 < x.2.val.weights i := by
    change 1 / 2 < boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
      q.val i
    rw [boundarySectorWeightsAffine_vertex]
    linarith [boundaryScaledRegion_height_lt (torusHorizontalCut a) (torusVerticalCut d) q hqt]
  have hp := boundaryInverseBranch_period b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q
  have ht : torusPeriodAffine (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
      (boundaryNormalizedPlane b i x.2.val.weights) ∈
        (torusLocalChart (torusHorizontalCut a) (torusVerticalCut d)).target := by
    rw [hx, hp]
    exact (boundaryScaledRegion_symm_mem (torusHorizontalCut a) (torusVerticalCut d) q hqt).2
  have hs : nativeTorusProjection (boundaryNormalizedPlane b i x.2.val.weights) ∈
      (torusLocalChart (torusHorizontalCut a) (torusVerticalCut d)).source := by
    have h := (torusLocalChart (torusHorizontalCut a) (torusVerticalCut d)).map_target ht
    rw [torusLocalChart_symm_apply, nativeTorusProjection_period] at h
    exact h
  have hsource := coreBoundaryTube_mk_of_normalized_source (torusHorizontalCut a) (torusVerticalCut
    d) x i hi hs
  have he := torusLocalChart_eq_period (torusHorizontalCut a) (torusVerticalCut d)
    (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) (boundaryNormalizedPlane b i x.2.val.weights)
      ht
  have hchart : coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d) (Quotient.mk _ x) = q
    := by
    apply Subtype.ext
    rw [coreBoundaryChart_representative _ _ x i hi hsource]
    change boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut d) x.2.val.weights
      = q.val
    rw [boundarySectorCoordinates_eq_affine b i _ _ (nativeBoundaryPeriod n) (nativeBoundaryPeriod
      m)
      x.2.val.weights (coreConeSimplex x i hi).property.2.ne he, hx]
    exact boundarySectorWeightsAffine_right_inv b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod
      m) q.val
  exact (congrArg (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm
    hchart).symm.trans
    ((coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).left_inv
      (by rw [coreBoundaryChart_source]; exact hsource))

end TauCeti.FigureEight
