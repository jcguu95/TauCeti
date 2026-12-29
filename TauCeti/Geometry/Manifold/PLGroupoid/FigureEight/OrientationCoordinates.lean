/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativePLAtlas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Original affine coordinates for native PL orientation

Original barycentric weights are expressed by the three independent coordinates
(w₀,w₁,w₂), with w₃ = 1 - w₀ - w₁ - w₂. The actual original chart formulas
are continuous affine maps from these coordinates into the existing real native
model. Their matrices use its fixed ordered product-coordinate basis.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual native model's ordered product coordinates. -/
def nativeCoordinateValues (q : (ℝ × ℝ) × ℝ) : Fin 3 → ℝ := ![q.1.1, q.1.2, q.2]

/-- The actual native model's ordered standard coordinate vectors. -/
def nativeCoordinateVector (j : Fin 3) : (ℝ × ℝ) × ℝ :=
  ![((1, 0), 0), ((0, 1), 0), ((0, 0), 1)] j

/-- Original four barycentric weights as a genuine continuous affine map of three independent
coordinates. -/
def originalWeightsAffine : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  let p0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let p1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let p2 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  (ContinuousLinearMap.pi ![p0, p1, p2, -p0 - p1 - p2]).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ ![0, 0, 0, 1]

/-- The original affine barycentric coordinate formula retains each original vertex index. -/
theorem originalWeightsAffine_apply (q : (ℝ × ℝ) × ℝ) :
    originalWeightsAffine q = ![q.1.1, q.1.2, q.2, 1 - q.1.1 - q.1.2 - q.2] := by
  funext k
  fin_cases k <;> simp [originalWeightsAffine]
  ring

/-- The four original affine coordinates have exactly the original total one. -/
theorem originalWeightsAffine_total (q : (ℝ × ℝ) × ℝ) : ∑ k, originalWeightsAffine q k = 1 := by
  rw [originalWeightsAffine_apply, Fin.sum_univ_four]
  simp

/-- The actual original sector chart on three independent barycentric coordinates. -/
def originalSectorAffine (c : Fin 2) (n : Fin 6) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp
    originalWeightsAffine)

/-- The actual original signed inherited-face branch on three independent barycentric coordinates.
-/
def originalFaceAffine (f : Fin 4) (b : Bool) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  planeModelAffineMap.comp ((nativeFaceCoordinatesCLM f b).toContinuousAffineMap.comp
    originalWeightsAffine)

/-- The actual original boundary period branch on three independent barycentric coordinates. -/
def originalBoundaryAffine (b : Bool) (i : Fin 4) (n m : ℤ) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (boundarySectorAffine b i n m).comp originalWeightsAffine

/-- The actual affine chart's linear matrix in the ordered native product-coordinate basis. -/
def nativeAffineMatrix (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => nativeCoordinateValues (A.contLinear (nativeCoordinateVector j)) i

/-- The actual matrix coefficient is the affine difference on the original standard coordinate
vector. -/
theorem nativeAffineMatrix_apply (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) (i j : Fin 3) :
    nativeAffineMatrix A i j = nativeCoordinateValues (A (nativeCoordinateVector j) - A 0) i := by
  have he := A.contLinear_apply_vsub (nativeCoordinateVector j) 0
  change A.contLinear (nativeCoordinateVector j - 0) = A (nativeCoordinateVector j) - A 0 at he
  simpa only [nativeAffineMatrix, sub_zero] using congrArg (fun q => nativeCoordinateValues q i) he

/-- The determinant of the actual chart's native coordinate matrix. -/
def nativeAffineDet (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) : ℝ := (nativeAffineMatrix A).det

end TauCeti.FigureEight
