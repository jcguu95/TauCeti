/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryInverseCells

/-!
# Exact affine inverse native model coordinates

Each original native period branch has an affine inverse on all real model
coordinates, with total original weight one. Its original-weight cell therefore
recovers an actual truncated standard simplex, and the forward original affine
formula returns the same model coordinates. No assertion about quotient-chart
compatibility is inferred from the ambient affine identities alone.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The genuine native affine original-weight recovery is a right inverse on all real model
coordinates. -/
theorem boundarySectorWeightsAffine_right_inv (b : Bool) (i : Fin 4) (n m : ℤ) (q : (ℝ × ℝ) × ℝ) :
    boundarySectorAffine b i n m (boundarySectorWeightsAffine b i n m q) = q := by
  have he := boundarySectorWeightsAffine_coordinates b i n m q
  rw [boundaryWeightCoordinatesCLM_apply, boundaryRecoveryCoordinatesAffine_apply] at he
  have h0 := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.1.1) he
  have h1 := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.1.2) he
  have hi := congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.2) he
  dsimp only at h0 h1 hi
  rw [boundarySectorAffine_apply, h0, h1, hi]
  apply Prod.ext
  · apply Prod.ext <;> dsimp only <;> ring
  · dsimp only; ring

/-- An actual inverse-weight cell reconstructs the original native standard simplex. -/
def boundaryInverseSimplex (b : Bool) (i : Fin 4) (n m : Bool) (q : boundaryInverseCell b i n m) :
    Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    (boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q.val)
  nonneg k := (q.property k).1
  total := by
    simpa [Finsupp.sum_fintype] using boundarySectorWeightsAffine_total b i (nativeBoundaryPeriod n)
      (nativeBoundaryPeriod m) q.val

/-- The reconstructed native simplex retains exactly the original affine recovered weights. -/
theorem boundaryInverseSimplex_weights (b : Bool) (i : Fin 4) (n m : Bool)
    (q : boundaryInverseCell b i n m) :
    (boundaryInverseSimplex b i n m q).weights =
      boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q.val := by
  rfl

/-- Every reconstructed original simplex lies in the actual native truncation polyhedron. -/
theorem boundaryInverseSimplex_mem (b : Bool) (i : Fin 4) (n m : Bool)
    (q : boundaryInverseCell b i n m) : boundaryInverseSimplex b i n m q ∈ truncatedTetrahedron :=
      by
  simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq]
  exact fun k => (q.property k).2

/-- The original affine development of each actual reconstructed simplex returns the same native
model point. -/
theorem boundaryInverseSimplex_coordinates (b : Bool) (i : Fin 4) (n m : Bool)
    (q : boundaryInverseCell b i n m) :
    boundarySectorAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
      (boundaryInverseSimplex b i n m q).weights = q.val :=
  boundarySectorWeightsAffine_right_inv b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q.val

end TauCeti.FigureEight
