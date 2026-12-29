/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.InteriorModel
public import TauCeti.Topology.PL.Product

/-!
# Continuous affine pieces in the original native simplex weights

The six actual transverse fan maps, their inverses, all original state weight
permutations, and every native sector coordinate map are continuous linear.
Recovered original weights are continuous affine. These formulas supply real
pieces for the original quotient charts and do not transport a PL structure
through a merely topological comparison.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transverse native fan unfolding as a continuous linear map. -/
def edgeFanLinearCLM (n : Fin 6) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun k =>
    edgeFanRay n k • ContinuousLinearMap.proj 0 +
      edgeFanRay (n + 1) k • ContinuousLinearMap.proj 1

/-- The continuous linear fan map retains the original native sector formula. -/
theorem edgeFanLinearCLM_apply (n : Fin 6) (x : Fin 2 → ℝ) :
    edgeFanLinearCLM n x = edgeFanLinearMap n x := by
  funext k
  simp [edgeFanLinearCLM, edgeFanLinearMap, mul_comm]

/-- The actual inverse determinant-one native fan coordinates as a continuous linear map. -/
def edgeFanInverseCLM (n : Fin 6) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![
    edgeFanRay (n + 1) 1 • ContinuousLinearMap.proj 0 -
      edgeFanRay (n + 1) 0 • ContinuousLinearMap.proj 1,
    edgeFanRay n 0 • ContinuousLinearMap.proj 1 -
      edgeFanRay n 1 • ContinuousLinearMap.proj 0]

/-- The continuous linear inverse retains the original native sector weight formula. -/
theorem edgeFanInverseCLM_apply (n : Fin 6) (x : Fin 2 → ℝ) :
    edgeFanInverseCLM n x = edgeFanLinearInverse n x := by
  funext k
  fin_cases k <;> simp [edgeFanInverseCLM, edgeFanLinearInverse]

/-- Every original face state permutes the native vertex weights continuously and linearly. -/
def faceStateWeightsCLM (s : FaceState) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (s.2.symm k)

/-- The original state action has exactly the actual continuous linear vertex-weight permutation. -/
theorem faceStateWeightsCLM_apply (s : FaceState) (x : Convexity.StdSimplex ℝ (Fin 4)) :
    faceStateWeightsCLM s x.weights = (faceStatePoint s x).2.weights := by
  funext k
  change x.weights (s.2.symm k) = (faceStatePoint s x).2.weights k
  simpa only [Equiv.apply_symm_apply] using (faceStatePoint_weights s x (s.2.symm k)).symm

/-- The native original sector coordinates as a continuous linear map on four vertex weights. -/
def nativeSectorCoordinatesCLM (c : Fin 2) (n : Fin 6) : (Fin 4 → ℝ) →L[ℝ] (ℝ × (Fin 2 → ℝ)) :=
  let p : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  (p (edgeSectorOrder c n 0) - p (edgeSectorOrder c n 1)).prod
    ((edgeFanLinearCLM n).comp (ContinuousLinearMap.pi ![
      p (edgeSectorOrder c n 2), p (edgeSectorOrder c n 3)]))

/-- The actual continuous linear native sector map retains the original simplex chart. -/
theorem nativeSectorCoordinatesCLM_apply (c : Fin 2) (n : Fin 6) (x : Convexity.StdSimplex ℝ (Fin
    4)) :
    nativeSectorCoordinatesCLM c n x.weights = edgeSectorCoordinates c n x := by
  apply Prod.ext
  · rfl
  · rw [nativeSectorCoordinatesCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      edgeFanLinearCLM_apply]
    rfl

/-- The original native fan recovery linear part on longitudinal and tangential coordinates. -/
def nativeSectorRecoveryCLM (n : Fin 6) : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  let v := (edgeFanInverseCLM n).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))
  let v0 := (ContinuousLinearMap.proj 0).comp v
  let v1 := (ContinuousLinearMap.proj 1).comp v
  ContinuousLinearMap.pi ![
    (1 / 2 : ℝ) • (-v0 - v1 + ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)),
    (1 / 2 : ℝ) • (-v0 - v1 - ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)), v0, v1]

/-- Genuine continuous affine recovery of the four original native sector weights. -/
def nativeSectorRecoveryAffine (n : Fin 6) : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (nativeSectorRecoveryCLM n).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ ![1 / 2, 1 / 2, 0, 0]

/-- The actual continuous affine sector recovery equals every original native recovered weight. -/
theorem nativeSectorRecoveryAffine_apply (n : Fin 6) (q : ℝ × (Fin 2 → ℝ)) :
    nativeSectorRecoveryAffine n q = edgeSectorRecoveredWeights n q := by
  funext k
  fin_cases k <;> simp [nativeSectorRecoveryAffine, nativeSectorRecoveryCLM,
    edgeSectorRecoveredWeights, edgeFanInverseCLM_apply] <;> ring

/-- The original actual sector weight recovery is PL on every real coordinate subset. -/
theorem isPLOn_edgeSectorRecoveredWeights (n : Fin 6) (s : Set (ℝ × (Fin 2 → ℝ))) :
    TauCeti.IsPLOn (edgeSectorRecoveredWeights n) s :=
  (TauCeti.isPLOn_continuousAffineMap (nativeSectorRecoveryAffine n) s).congr
    (fun q _ => (nativeSectorRecoveryAffine_apply n q).symm)

/-- Every actual native sector coordinate formula is PL on original real vertex-weight subsets. -/
theorem isPLOn_nativeSectorCoordinates (c : Fin 2) (n : Fin 6) (s : Set (Fin 4 → ℝ)) :
    TauCeti.IsPLOn (nativeSectorCoordinatesCLM c n) s :=
  TauCeti.isPLOn_continuousAffineMap (nativeSectorCoordinatesCLM c n).toContinuousAffineMap s

end TauCeti.FigureEight
