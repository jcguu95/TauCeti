/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationCoordinates

/-!
# Determinants of the actual original native affine chart branches

The matrices are those of the actual continuous affine chart formulas in the
original three independent barycentric coordinates and the ordered native model.
These certificates support coherent PL orientation of the actual atlas; the
complete orientation and positive-transition construction are separate steps.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The exact original vertex order in every prescribed native edge sector. -/
theorem edgeSectorOrder_table (c : Fin 2) (n : Fin 6) :
    edgeSectorOrder c n = ![![![0, 1, 3, 2], ![0, 2, 1, 3], ![3, 1, 2, 0], ![0, 1, 3, 2], ![0, 2, 1,
      3], ![3, 1, 2, 0]], ![![0, 3, 2, 1], ![3, 0, 1, 2], ![2, 3, 1, 0], ![1, 2, 3, 0], ![2, 1, 0,
      3], ![3, 2, 0, 1]]] c n := by
  revert c n
  decide

/-- All twelve original edge-sector affine branches have the same negative determinant. -/
theorem nativeAffineDet_originalSectorAffine (c : Fin 2) (n : Fin 6) :
    nativeAffineDet (originalSectorAffine c n) = -2 := by
  simp only [nativeAffineDet, Matrix.det_fin_three, nativeAffineMatrix_apply]
  fin_cases c <;> fin_cases n <;>
    norm_num [nativeCoordinateValues, nativeCoordinateVector, originalSectorAffine,
      originalWeightsAffine_apply, planeModelAffineMap_apply, nativeSectorCoordinatesCLM,
      edgeFanLinearCLM, edgeSectorOrder_table, edgeFanRay]

/-- The exact original vertex order on both native branches of every inherited face. -/
theorem faceTwoState_table (f : Fin 4) (b : Bool) (k : Fin 4) :
    (faceTwoState f b).2 k = (if b then ![![0, 2, 3, 1], ![3, 2, 1, 0], ![3, 1, 0, 2], ![0, 2, 1,
      3]] else ![![3, 1, 2, 0], ![0, 3, 2, 1], ![0, 1, 3, 2], ![0, 1, 2, 3]]) f k := by
  revert f b k
  decide

/-- Both original inherited-face branches have the same determinant with their actual signed normal.
-/
theorem nativeAffineDet_originalFaceAffine (f : Fin 4) (b : Bool) :
    nativeAffineDet (originalFaceAffine f b) = if f = 3 then -1 else 1 := by
  simp only [nativeAffineDet, Matrix.det_fin_three, nativeAffineMatrix_apply]
  fin_cases f <;> cases b <;>
    norm_num [nativeCoordinateValues, nativeCoordinateVector, originalFaceAffine,
      originalWeightsAffine_apply, planeModelAffineMap_apply, nativeFaceCoordinatesCLM,
        faceTwoState_table]

/-- Every actual original boundary branch has the same negative determinant, for arbitrary integer
periods. -/
theorem nativeAffineDet_originalBoundaryAffine (b : Bool) (i : Fin 4) (n m : ℤ) :
    nativeAffineDet (originalBoundaryAffine b i n m) = -16 := by
  simp only [nativeAffineDet, Matrix.det_fin_three, nativeAffineMatrix_apply]
  cases b <;> fin_cases i <;>
    norm_num [nativeCoordinateValues, nativeCoordinateVector, originalBoundaryAffine,
      originalWeightsAffine_apply, boundarySectorAffine_apply, boundaryDevelopmentCLM_apply,
      boundaryDevelopment, boundaryVertex, Fin.sum_univ_four] <;> ring

end TauCeti.FigureEight
