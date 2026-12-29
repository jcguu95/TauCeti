/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryWeightCoordinates

/-!
# Actual affine inverse original weights of native boundary sectors

A fixed genuine period branch recovers the two original developments from
native tangential coordinates and inward height. The invertible original
boundary-weight map then recovers all four original simplex weights by a
continuous affine map. Every actual boundary-chart representative has such an
inverse branch with the exact original integer periods.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Original development, high vertex weight and total one recovered on a fixed native period
branch. -/
def boundaryRecoveryCoordinatesAffine (n m : ℤ) :
    ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (((ℝ × ℝ) × ℝ) × ℝ) :=
  let p0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let p1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let ph := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  ((((p0 - (4 * (n : ℝ)) • ph).prod (p1 - (16 * (m : ℝ)) • ph)).prod (-ph)).prod
    0).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (((-(n : ℝ), -4 * (m : ℝ)), 3 / 4), 1)

/-- The native period branch recovers precisely the two original developments, vertex weight and
total one. -/
theorem boundaryRecoveryCoordinatesAffine_apply (n m : ℤ) (q : (ℝ × ℝ) × ℝ) :
    boundaryRecoveryCoordinatesAffine n m q =
      (((q.1.1 - (1 + 4 * q.2) * n, q.1.2 - (4 + 16 * q.2) * m), 3 / 4 - q.2), 1) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> simp [boundaryRecoveryCoordinatesAffine] <;> ring
    · simp [boundaryRecoveryCoordinatesAffine]; ring
  · simp [boundaryRecoveryCoordinatesAffine]

/-- Genuine continuous affine recovery of original boundary-sector simplex weights. -/
def boundarySectorWeightsAffine (b : Bool) (i : Fin 4) (n m : ℤ) :
    ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (boundaryWeightCoordinatesEquiv b i).symm.toContinuousLinearMap.toContinuousAffineMap.comp
    (boundaryRecoveryCoordinatesAffine n m)

/-- The actual recovered original weights have precisely their original native development
coordinates. -/
theorem boundarySectorWeightsAffine_coordinates (b : Bool) (i : Fin 4) (n m : ℤ) (q : (ℝ × ℝ) × ℝ) :
    boundaryWeightCoordinatesCLM b i (boundarySectorWeightsAffine b i n m q) =
      boundaryRecoveryCoordinatesAffine n m q :=
  (boundaryWeightCoordinatesEquiv b i).apply_symm_apply _

/-- The actual affine original-weight recovery always retains total weight one. -/
theorem boundarySectorWeightsAffine_total (b : Bool) (i : Fin 4) (n m : ℤ) (q : (ℝ × ℝ) × ℝ) :
    ∑ k, boundarySectorWeightsAffine b i n m q k = 1 := by
  have he := boundarySectorWeightsAffine_coordinates b i n m q
  rw [boundaryWeightCoordinatesCLM_apply, boundaryRecoveryCoordinatesAffine_apply] at he
  exact congrArg Prod.snd he

/-- The genuine affine recovered original high vertex weight is exactly cutoff minus inward height.
-/
theorem boundarySectorWeightsAffine_vertex (b : Bool) (i : Fin 4) (n m : ℤ) (q : (ℝ × ℝ) × ℝ) :
    boundarySectorWeightsAffine b i n m q i = 3 / 4 - q.2 := by
  have he := boundarySectorWeightsAffine_coordinates b i n m q
  rw [boundaryWeightCoordinatesCLM_apply, boundaryRecoveryCoordinatesAffine_apply] at he
  exact congrArg (fun r : ((ℝ × ℝ) × ℝ) × ℝ => r.1.2) he

/-- The original native boundary-sector affine formula has the actual affine original-weight left
inverse. -/
theorem boundarySectorWeightsAffine_left_inv (b : Bool) (i : Fin 4) (n m : ℤ) (w : Fin 4 → ℝ)
    (hw : ∑ k, w k = 1) : boundarySectorWeightsAffine b i n m (boundarySectorAffine b i n m w) = w
      := by
  apply (boundaryWeightCoordinatesEquiv b i).injective
  rw [boundaryWeightCoordinatesEquiv_apply, boundarySectorWeightsAffine_coordinates,
    boundaryWeightCoordinatesEquiv_apply, boundaryRecoveryCoordinatesAffine_apply,
    boundarySectorAffine_apply, boundaryWeightCoordinatesCLM_apply]
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  · exact hw.symm

/-- Every genuine boundary-sector original-weight inverse branch is PL on every real
model-coordinate subset. -/
theorem isPLOn_boundarySectorWeightsAffine (b : Bool) (i : Fin 4) (n m : ℤ) (s : Set ((ℝ × ℝ) × ℝ))
    :
    TauCeti.IsPLOn (boundarySectorWeightsAffine b i n m) s :=
  TauCeti.isPLOn_continuousAffineMap _ s

/-- The actual boundary chart at every original representative has an exact affine native-period
weight recovery. -/
theorem coreBoundaryChart_recoveredWeights (a d : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a d) :
    ∃ n m : ℤ, boundarySectorWeightsAffine x.1 i n m
      (coreBoundaryChart a d (Quotient.mk _ x)).val = x.2.val.weights := by
  have hs := coreBoundaryChart_sector_source a d x i hi hq
  obtain ⟨n, m, hn, hm⟩ := torusLocalChart_period_shift a d (boundaryNormalizedPlane x.1 i
    x.2.val.weights) hs.2
  have he : torusLocalChart a d (nativeTorusProjection (boundaryNormalizedPlane x.1 i
    x.2.val.weights)) =
      torusPeriodAffine n m (boundaryNormalizedPlane x.1 i x.2.val.weights) := by
    rw [torusPeriodAffine_apply]
    exact Prod.ext hn hm
  have hc : (coreBoundaryChart a d (Quotient.mk _ x)).val = boundarySectorAffine x.1 i n m
    x.2.val.weights :=
    (coreBoundaryChart_representative a d x i hi hq).trans
      (boundarySectorCoordinates_eq_affine x.1 i a d n m x.2.val.weights hs.1.ne he)
  refine ⟨n, m, ?_⟩
  rw [hc]
  exact boundarySectorWeightsAffine_left_inv x.1 i n m x.2.val.weights x.2.val.total_of_fintype

end TauCeti.FigureEight
