/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryChartRepresentatives
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PlaneModelPL
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invertible original native boundary-weight coordinates

The two actual affine boundary developments, original high vertex weight and
total weight give four independent real coordinates. Each of the eight
original triangles gives an invertible continuous linear map, without assuming
positivity or transporting a PL structure through normalized radial maps.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The two original developments, high vertex weight and total weight as continuous linear
coordinates. -/
def boundaryWeightCoordinatesCLM (b : Bool) (i : Fin 4) :
    (Fin 4 → ℝ) →L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  (((boundaryDevelopmentCLM b i 0).prod (boundaryDevelopmentCLM b i 1)).prod
    (ContinuousLinearMap.proj i)).prod (∑ j : Fin 4, ContinuousLinearMap.proj j)

/-- The actual continuous linear boundary-weight coordinates retain the original four real formulas.
-/
theorem boundaryWeightCoordinatesCLM_apply (b : Bool) (i : Fin 4) (w : Fin 4 → ℝ) :
    boundaryWeightCoordinatesCLM b i w =
      (((boundaryDevelopmentCLM b i 0 w, boundaryDevelopmentCLM b i 1 w), w i), ∑ j, w j) := by
  simp [boundaryWeightCoordinatesCLM, Fin.sum_univ_four]

/-- Each of the actual eight original boundary triangles gives independent native weight
coordinates. -/
theorem boundaryWeightCoordinatesCLM_injective (b : Bool) (i : Fin 4) :
    Function.Injective (boundaryWeightCoordinatesCLM b i) := by
  intro x y h
  rw [boundaryWeightCoordinatesCLM_apply, boundaryWeightCoordinatesCLM_apply] at h
  have h0 := congrArg (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) h
  have h1 := congrArg (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) h
  have hi := congrArg (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) h
  have hs := congrArg (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2) h
  simp only [boundaryDevelopmentCLM_apply] at h0 h1
  cases b <;> fin_cases i <;>
    norm_num [boundaryDevelopment, boundaryVertex, Fin.sum_univ_four] at h0 h1 hi hs
  all_goals
    have hx0 : x 0 = y 0 := by linarith
    have hx1 : x 1 = y 1 := by linarith
    have hx2 : x 2 = y 2 := by linarith
    have hx3 : x 3 = y 3 := by linarith
    funext k
    fin_cases k
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3

/-- The actual original boundary-weight map is a continuous linear equivalence in real dimension
four. -/
def boundaryWeightCoordinatesEquiv (b : Bool) (i : Fin 4) :
    (Fin 4 → ℝ) ≃L[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  ((boundaryWeightCoordinatesCLM b i).toLinearMap.linearEquivOfInjective
    (boundaryWeightCoordinatesCLM_injective b i) (by simp)).toContinuousLinearEquiv

/-- The actual continuous linear equivalence has exactly the original native boundary-weight
coordinates. -/
theorem boundaryWeightCoordinatesEquiv_apply (b : Bool) (i : Fin 4) (w : Fin 4 → ℝ) :
    boundaryWeightCoordinatesEquiv b i w = boundaryWeightCoordinatesCLM b i w := rfl

end TauCeti.FigureEight
