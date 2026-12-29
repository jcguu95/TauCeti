/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationChartFlip

/-!
# Exact original affine inverses for native orientation

Project the original four weights to their three independent coordinates. Total
one recovers the fourth weight exactly. Original sector, signed-face, adjusted-face, and boundary
period branches
have genuine global affine inverses in these coordinates, retaining the same
original weights used by the actual quotient chart branches.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The three independent coordinates of the original four barycentric weights. -/
def originalCoordinatesCLM : (Fin 4 → ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)).prod (ContinuousLinearMap.proj 2)

/-- Original three-coordinate projection retains each original independent vertex weight. -/
theorem originalCoordinatesCLM_apply (w : Fin 4 → ℝ) : originalCoordinatesCLM w = ((w 0, w 1), w 2)
    := rfl

/-- Total one recovers all four original vertex weights from the independent coordinates. -/
theorem originalWeightsAffine_originalCoordinatesCLM (w : Fin 4 → ℝ) (ht : ∑ k, w k = 1) :
    originalWeightsAffine (originalCoordinatesCLM w) = w := by
  rw [originalCoordinatesCLM_apply, originalWeightsAffine_apply]
  simp only [Fin.sum_univ_four] at ht
  funext k
  fin_cases k <;> simp
  linarith

/-- Every original native sector affine inverse retains total weight one on all real model
coordinates. -/
theorem nativeSectorWeightsAffine_total (c : Fin 2) (n : Fin 6) (q : (ℝ × ℝ) × ℝ) :
    ∑ k, nativeSectorWeightsAffine c n q k = 1 := by
  rw [nativeSectorWeightsAffine_apply]
  have he := Equiv.sum_comp (edgeSectorPermutation c n).symm
    (edgeSectorRecoveredWeights n (planeModelHomeomorph.symm q))
  exact he.trans (edgeSectorRecoveredWeights_total n (planeModelHomeomorph.symm q))

/-- Native sector inverse weights recover the exact original ordered weights, for every real
coordinate. -/
theorem nativeSectorWeightsAffine_ordered (c : Fin 2) (n : Fin 6) (q : (ℝ × ℝ) × ℝ) (k : Fin 4) :
    nativeSectorWeightsAffine c n q (edgeSectorOrder c n k) =
      edgeSectorRecoveredWeights n (planeModelHomeomorph.symm q) k := by
  rw [nativeSectorWeightsAffine_apply]
  change edgeSectorRecoveredWeights n (planeModelHomeomorph.symm q)
    ((edgeSectorPermutation c n).symm (edgeSectorPermutation c n k)) = _
  rw [Equiv.symm_apply_apply]

/-- The genuine original sector forward formula is the global right inverse of its original affine
weights. -/
theorem nativeSectorCoordinatesCLM_nativeSectorWeightsAffine (c : Fin 2) (n : Fin 6) (q : (ℝ × ℝ) ×
    ℝ) :
    nativeSectorCoordinatesCLM c n (nativeSectorWeightsAffine c n q) = planeModelHomeomorph.symm q
      := by
  apply Prod.ext
  · change nativeSectorWeightsAffine c n q (edgeSectorOrder c n 0) -
      nativeSectorWeightsAffine c n q (edgeSectorOrder c n 1) = _
    rw [nativeSectorWeightsAffine_ordered, nativeSectorWeightsAffine_ordered]
    simp [edgeSectorRecoveredWeights]
    ring
  · rw [nativeSectorCoordinatesCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      edgeFanLinearCLM_apply]
    change edgeFanLinearMap n ![nativeSectorWeightsAffine c n q (edgeSectorOrder c n 2),
      nativeSectorWeightsAffine c n q (edgeSectorOrder c n 3)] = _
    rw [nativeSectorWeightsAffine_ordered, nativeSectorWeightsAffine_ordered]
    have hv : ![edgeFanLinearInverse n (planeModelHomeomorph.symm q).2 0,
      edgeFanLinearInverse n (planeModelHomeomorph.symm q).2 1] = edgeFanLinearInverse n
        (planeModelHomeomorph.symm q).2 := by
      funext k; fin_cases k <;> rfl
    have hg := edgeFanLinear_right_inv n (planeModelHomeomorph.symm q).2
    rw [← hv] at hg
    simpa [edgeSectorRecoveredWeights] using hg

/-- The actual original three-coordinate affine inverse for a native sector chart. -/
def originalSectorInverseAffine (c : Fin 2) (n : Fin 6) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  originalCoordinatesCLM.toContinuousAffineMap.comp (nativeSectorWeightsAffine c n)

/-- The actual original sector forward and inverse affine maps compose to the identity on the whole
real model. -/
theorem originalSectorAffine_comp_inverse (c : Fin 2) (n : Fin 6) :
    (originalSectorAffine c n).comp (originalSectorInverseAffine c n) = ContinuousAffineMap.id ℝ ((ℝ
      × ℝ) × ℝ) := by
  apply ContinuousAffineMap.ext
  intro q
  change planeModelAffineMap (nativeSectorCoordinatesCLM c n
    (originalWeightsAffine (originalCoordinatesCLM (nativeSectorWeightsAffine c n q)))) = q
  rw [originalWeightsAffine_originalCoordinatesCLM _ (nativeSectorWeightsAffine_total c n q),
    nativeSectorCoordinatesCLM_nativeSectorWeightsAffine, ← planeModelHomeomorph_apply]
  exact planeModelHomeomorph.apply_symm_apply q

/-- Every pair of original native sector branches has a positive affine transition determinant. -/
theorem originalSectorTransition_det_pos (c c' : Fin 2) (n n' : Fin 6) :
    0 < nativeAffineDet ((originalSectorAffine c' n').comp (originalSectorInverseAffine c n)) := by
  apply nativeAffineDet_transition_pos (originalSectorAffine c n)
  · rw [nativeAffineDet_originalSectorAffine]; norm_num
  · rw [nativeAffineDet_originalSectorAffine]; norm_num
  · exact originalSectorAffine_comp_inverse c n

/-- Every original signed-face affine inverse retains total weight one on the entire real model. -/
theorem nativeFaceWeightsAffine_total (f : Fin 4) (b : Bool) (q : (ℝ × ℝ) × ℝ) :
    ∑ k, nativeFaceWeightsAffine f b q k = 1 := by
  change ∑ k, faceSignedRecoveryAffine b (planeModelInverseAffine q) ((faceTwoState f b).2.symm k) =
    1
  have he := Equiv.sum_comp (faceTwoState f b).2.symm (faceSignedRecoveryAffine b
    (planeModelInverseAffine q))
  apply he.trans
  change ∑ k, faceRecoveryAffine (faceSignedNormalCLM b (planeModelInverseAffine q)) k = 1
  rw [faceRecoveryAffine_apply, Fin.sum_univ_four]
  simp

/-- Original signed-face inverse weights retain the actual original ordered native state
coordinates. -/
theorem nativeFaceWeightsAffine_ordered (f : Fin 4) (b : Bool) (q : (ℝ × ℝ) × ℝ) (k : Fin 4) :
    nativeFaceWeightsAffine f b q ((faceTwoState f b).2 k) = faceSignedRecoveryAffine b
      (planeModelInverseAffine q) k := by
  change faceSignedRecoveryAffine b (planeModelInverseAffine q) ((faceTwoState f b).2.symm
    ((faceTwoState f b).2 k)) = _
  rw [Equiv.symm_apply_apply]

/-- The original signed-face forward formula recovers the actual affine inverse on the whole real
model. -/
theorem nativeFaceCoordinatesCLM_nativeFaceWeightsAffine (f : Fin 4) (b : Bool) (q : (ℝ × ℝ) × ℝ) :
    nativeFaceCoordinatesCLM f b (nativeFaceWeightsAffine f b q) = planeModelHomeomorph.symm q := by
  have hplane := (planeModelHomeomorph_symm_apply q).symm
  apply Prod.ext
  · cases b
    · change nativeFaceWeightsAffine f false q ((faceTwoState f false).2 3) = _
      rw [nativeFaceWeightsAffine_ordered, hplane]
      simp [faceSignedRecoveryAffine, faceSignedNormalCLM, faceRecoveryAffine_apply]
    · change -nativeFaceWeightsAffine f true q ((faceTwoState f true).2 3) = _
      rw [nativeFaceWeightsAffine_ordered, hplane]
      simp [faceSignedRecoveryAffine, faceSignedNormalCLM, faceRecoveryAffine_apply]
  · funext k
    fin_cases k
    · change nativeFaceWeightsAffine f b q ((faceTwoState f b).2 0) = _
      rw [nativeFaceWeightsAffine_ordered, hplane]
      simp [faceSignedRecoveryAffine, faceSignedNormalCLM, faceRecoveryAffine_apply]
    · change nativeFaceWeightsAffine f b q ((faceTwoState f b).2 1) = _
      rw [nativeFaceWeightsAffine_ordered, hplane]
      simp [faceSignedRecoveryAffine, faceSignedNormalCLM, faceRecoveryAffine_apply]

/-- The actual original three-coordinate affine inverse of an inherited-face branch. -/
def originalFaceInverseAffine (f : Fin 4) (b : Bool) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  originalCoordinatesCLM.toContinuousAffineMap.comp (nativeFaceWeightsAffine f b)

/-- Original signed-face forward and inverse branches compose to the identity on the entire real
native model. -/
theorem originalFaceAffine_comp_inverse (f : Fin 4) (b : Bool) :
    (originalFaceAffine f b).comp (originalFaceInverseAffine f b) = ContinuousAffineMap.id ℝ ((ℝ ×
      ℝ) × ℝ) := by
  apply ContinuousAffineMap.ext
  intro q
  change planeModelAffineMap (nativeFaceCoordinatesCLM f b
    (originalWeightsAffine (originalCoordinatesCLM (nativeFaceWeightsAffine f b q)))) = q
  rw [originalWeightsAffine_originalCoordinatesCLM _ (nativeFaceWeightsAffine_total f b q),
    nativeFaceCoordinatesCLM_nativeFaceWeightsAffine, ← planeModelHomeomorph_apply]
  exact planeModelHomeomorph.apply_symm_apply q

/-- The actual original affine inverse after the native inherited-face orientation adjustment. -/
def nativeOrientedFaceInverseAffine (f : Fin 4) (b : Bool) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (originalFaceInverseAffine f b).comp (nativeFaceOrientationChange f)

/-- The adjusted original inherited-face forward and inverse are exact affine inverses on the entire
real native model. -/
theorem nativeOrientedFaceAffine_comp_inverse (f : Fin 4) (b : Bool) :
    (nativeOrientedFaceAffine f b).comp (nativeOrientedFaceInverseAffine f b) =
      ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  apply ContinuousAffineMap.ext
  intro q
  have hi := congrArg (fun A => A (nativeFaceOrientationChange f q))
    (originalFaceAffine_comp_inverse f b)
  change originalFaceAffine f b (originalFaceInverseAffine f b (nativeFaceOrientationChange f q)) =
    nativeFaceOrientationChange f q at hi
  change nativeFaceOrientationChange f (originalFaceAffine f b (originalFaceInverseAffine f b
    (nativeFaceOrientationChange f q))) = q
  rw [hi]
  by_cases hf : f = 3 <;> simp [nativeFaceOrientationChange, hf, nativeTangentialSwapAffine_apply]

/-- The original three-coordinate affine inverse of an actual native boundary period branch. -/
def originalBoundaryInverseAffine (b : Bool) (i : Fin 4) (n m : ℤ) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) ×
    ℝ) :=
  originalCoordinatesCLM.toContinuousAffineMap.comp (boundarySectorWeightsAffine b i n m)

/-- Every actual original boundary forward and inverse period branch composes to the identity on the
whole native model. -/
theorem originalBoundaryAffine_comp_inverse (b : Bool) (i : Fin 4) (n m : ℤ) :
    (originalBoundaryAffine b i n m).comp (originalBoundaryInverseAffine b i n m) =
      ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ) := by
  apply ContinuousAffineMap.ext
  intro q
  change boundarySectorAffine b i n m
    (originalWeightsAffine (originalCoordinatesCLM (boundarySectorWeightsAffine b i n m q))) = q
  rw [originalWeightsAffine_originalCoordinatesCLM _ (boundarySectorWeightsAffine_total b i n m q)]
  exact boundarySectorWeightsAffine_right_inv b i n m q

end TauCeti.FigureEight
