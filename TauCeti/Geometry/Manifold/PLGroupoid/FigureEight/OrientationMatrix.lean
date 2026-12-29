/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationCoordinates
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The actual coordinate matrix of native affine charts

The ordered native product coordinates form a linear equivalence with Fin 3
coordinates. The matrix used for the native orientation certificates is exactly
the standard matrix of the conjugated original continuous affine linear part.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual native product-coordinate linear equivalence. -/
def nativeCoordinateLinearEquiv : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := nativeCoordinateValues
  invFun q := ((q 0, q 1), q 2)
  left_inv q := rfl
  right_inv q := by funext i; fin_cases i <;> rfl
  map_add' q r := by funext i; fin_cases i <;> rfl
  map_smul' c q := by funext i; fin_cases i <;> rfl

/-- The original ordered product vectors are the true inverse images of the standard coordinate
basis. -/
theorem nativeCoordinateLinearEquiv_symm_single (j : Fin 3) :
    nativeCoordinateLinearEquiv.symm (Pi.single j 1) = nativeCoordinateVector j := by
  let v : Fin 3 → ℝ := Pi.single j 1
  change ((v 0, v 1), v 2) = nativeCoordinateVector j
  fin_cases j <;> simp [v, nativeCoordinateVector]

/-- The native affine matrix is precisely the standard matrix of the actual conjugated continuous
linear part. -/
theorem nativeAffineMatrix_eq_toMatrix (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) :
    nativeAffineMatrix A = LinearMap.toMatrix'
      (nativeCoordinateLinearEquiv.toLinearMap.comp
        (A.contLinear.toLinearMap.comp nativeCoordinateLinearEquiv.symm.toLinearMap)) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change nativeCoordinateValues (A.contLinear (nativeCoordinateVector j)) i =
    nativeCoordinateValues (A.contLinear (nativeCoordinateLinearEquiv.symm (Pi.single j 1))) i
  rw [nativeCoordinateLinearEquiv_symm_single]

/-- Matrices of actual native affine chart compositions multiply in the same ordered model basis. -/
theorem nativeAffineMatrix_comp (A B : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) :
    nativeAffineMatrix (A.comp B) = nativeAffineMatrix A * nativeAffineMatrix B := by
  rw [nativeAffineMatrix_eq_toMatrix, nativeAffineMatrix_eq_toMatrix,
    nativeAffineMatrix_eq_toMatrix,
    ← LinearMap.toMatrix'_comp]
  congr 1

/-- Determinants of actual native affine chart compositions multiply in the same original
coordinates. -/
theorem nativeAffineDet_comp (A B : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) :
    nativeAffineDet (A.comp B) = nativeAffineDet A * nativeAffineDet B := by
  simp only [nativeAffineDet, nativeAffineMatrix_comp, Matrix.det_mul]

/-- The identity's actual native coordinate matrix is the identity matrix. -/
theorem nativeAffineMatrix_id :
    nativeAffineMatrix (ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ)) = 1 := by
  ext i j
  rw [nativeAffineMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [nativeCoordinateValues, nativeCoordinateVector, Matrix.one_apply]

/-- The original identity chart has determinant one in the same native coordinates. -/
theorem nativeAffineDet_id : nativeAffineDet (ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ)) = 1 := by
  simp only [nativeAffineDet, nativeAffineMatrix_id, Matrix.det_one]

/-- Two negative original chart matrices give a positive actual transition whenever the source
inverse is exact. -/
theorem nativeAffineDet_transition_pos (A A' B : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ))
    (hA : nativeAffineDet A < 0) (hA' : nativeAffineDet A' < 0)
    (hAB : A.comp B = ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ)) :
    0 < nativeAffineDet (A'.comp B) := by
  have he := congrArg nativeAffineDet hAB
  rw [nativeAffineDet_comp, nativeAffineDet_id] at he
  have hB : nativeAffineDet B < 0 := by nlinarith
  rw [nativeAffineDet_comp]
  exact mul_pos_of_neg_of_neg hA' hB

end TauCeti.FigureEight
