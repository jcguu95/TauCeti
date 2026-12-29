/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceAffineCoordinates

/-!
# Actual affine inverse branches of native inherited-face charts

The two original signed half-spaces cover the real model. On each half-space
in the actual target, the native signed inverse simplex is a genuine original
compact representative of the actual inverse chart. Its original weights are
the corresponding continuous affine recovery, with the same original face map.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual signed original face sector in the common affine model. -/
def nativeFaceInverseCell (b : Bool) : Set ((ℝ × ℝ) × ℝ) :=
  if b then {q | q.2 ≤ 2} else {q | 2 ≤ q.2}

/-- Each original signed face inverse cell is an actual affine half-space. -/
theorem isConvexPolyhedron_nativeFaceInverseCell (b : Bool) : TauCeti.IsConvexPolyhedron
    (nativeFaceInverseCell b) := by
  cases b
  · exact TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ _ 2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  · exact TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
    ℝ).toContinuousAffineMap
      (ContinuousAffineMap.const ℝ _ 2)

/-- Both actual original signed face cells cover all real model coordinates. -/
theorem nativeFaceInverseCell_cover (q : (ℝ × ℝ) × ℝ) : q ∈ ⋃ b, nativeFaceInverseCell b := by
  rcases le_total q.2 2 with h | h
  · exact mem_iUnion.mpr ⟨true, h⟩
  · exact mem_iUnion.mpr ⟨false, h⟩

/-- Every original signed face inverse branch in the actual target reconstructs the genuine quotient
inverse and original affine weights. -/
theorem nativeFaceChart_inverse_branch (f : Fin 4) (δ : ℝ)
    (p : CoreFaceTube f δ) (q : NativeHalfSpace)
    (hq : q ∈ (nativeInteriorChart (.face f δ p)).target) (b : Bool)
    (hc : q.val ∈ nativeFaceInverseCell b) :
    ∃ z : FaceTubePieces δ, z.1 = b ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (faceCorePiece f δ z) =
        (nativeInteriorChart (.face f δ p)).symm q ∧
      nativeFaceWeightsAffine f b q.val = (faceTubePiecesOriginal f δ z).2.weights := by
  let e := nativeInteriorChart (.face f δ p)
  have ht : planeModelHomeomorph.symm q.val ∈ faceTubePlaneRegion δ := by
    simpa only [nativeInteriorChart_target, nativeInteriorTarget, planeModelRegion, mem_ofPred_eq]
      using hq
  let t : faceTubePlaneRegion δ := ⟨planeModelHomeomorph.symm q.val, ht⟩
  have hb : if b then t.val.1 ≤ 0 else 0 ≤ t.val.1 := by
    change if b then q.val.2 - 2 ≤ 0 else 0 ≤ q.val.2 - 2
    cases b
    · change 2 ≤ q.val.2 at hc
      change 0 ≤ q.val.2 - 2
      linarith
    · change q.val.2 ≤ 2 at hc
      change q.val.2 - 2 ≤ 0
      linarith
  let z : FaceTubePieces δ := ⟨b, faceTubePlaneSimplex δ t, faceTubePlaneSimplex_mem δ t⟩
  have hz : faceTubeCoordinates δ z = t.val := faceTubePlaneSimplex_coordinates δ b t hb
  have hreal : planeModelHomeomorph (faceTubeCoordinates δ z) = q.val := by
    rw [hz]
    exact planeModelHomeomorph.apply_symm_apply q.val
  have hchart : e (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (faceCorePiece f δ z)) =
    q := by
    apply Subtype.ext
    exact (nativeFaceChart_mk f δ p z).trans hreal
  have hleft := e.left_inv (by
    rw [nativeInteriorChart_source]
    exact (coreFaceRepresentative f δ z).property)
  refine ⟨z, rfl, ?_, ?_⟩
  · exact ((congrArg e.symm hchart).symm.trans hleft).symm
  · exact (congrArg (nativeFaceWeightsAffine f b) hreal).symm.trans (nativeFaceWeightsAffine_mk f δ
    z)

end TauCeti.FigureEight
