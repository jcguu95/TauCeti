/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceRepresentatives
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceInversePL

/-!
# Original affine formulas for actual inherited-face charts

Each original two-state face sector has continuous linear signed coordinates
and continuous affine original-weight recovery in the common native model.
The actual quotient chart uses those same original representative formulas.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Signed coordinates on one original inherited-face state, in original vertex weights. -/
def nativeFaceCoordinatesCLM (f : Fin 4) (b : Bool) : (Fin 4 → ℝ) →L[ℝ] (ℝ × (Fin 2 → ℝ)) :=
  let p : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj ((faceTwoState f b).2
    k)
  (if b then -p 3 else p 3).prod (ContinuousLinearMap.pi ![p 0, p 1])

/-- The genuine original face-state linear map retains the actual signed native tube coordinates. -/
theorem nativeFaceCoordinatesCLM_mk (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    nativeFaceCoordinatesCLM f x.1 (faceTubePiecesOriginal f δ x).2.weights = faceTubeCoordinates δ
      x := by
  rcases x with ⟨b, z⟩
  apply Prod.ext
  · cases b <;>
      simp [nativeFaceCoordinatesCLM, faceTubeCoordinates, faceTubePiecesOriginal,
        faceStatePoint_weights]
  · funext k
    fin_cases k <;> simp [nativeFaceCoordinatesCLM, faceTubeCoordinates, faceTubePiecesOriginal,
      faceStatePoint_weights]

/-- On every actual source representative the original face chart is its genuine affine model
formula. -/
theorem nativeFaceChart_source_mk (f : Fin 4) (δ : ℝ)
    (p : CoreFaceTube f δ) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeInteriorChart (.face f
      δ p)).source) :
    (nativeInteriorChart (.face f δ p) (Quotient.mk _ x)).val =
      planeModelAffineMap (nativeFaceCoordinatesCLM f x.1 x.2.val.weights) := by
  obtain ⟨z, rfl⟩ := nativeFaceChart_source_original f δ p x hx
  rw [nativeFaceChart_mk, planeModelHomeomorph_apply]
  rw [← nativeFaceCoordinatesCLM_mk f δ z]
  rfl

/-- Unsigned normal and tangential coordinates recovered on one original signed face sector. -/
def faceSignedNormalCLM (b : Bool) : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (ℝ × (Fin 2 → ℝ)) :=
  (if b then -(ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)) else ContinuousLinearMap.fst ℝ ℝ (Fin 2 →
    ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ))

/-- Genuine affine native base-weight recovery on a fixed original signed face sector. -/
def faceSignedRecoveryAffine (b : Bool) : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  faceRecoveryAffine.comp (faceSignedNormalCLM b).toContinuousAffineMap

/-- On the actual original signed half-space, affine recovery equals the genuine native face inverse
weights. -/
theorem faceSignedRecoveryAffine_eq (b : Bool) (q : ℝ × (Fin 2 → ℝ))
    (hq : if b then q.1 ≤ 0 else 0 ≤ q.1) : faceSignedRecoveryAffine b q = faceTubeRecoveredWeights
      q := by
  cases b
  · change faceRecoveryAffine q = _
    rw [faceRecoveryAffine_apply]
    simp only [faceTubeRecoveredWeights, abs_of_nonneg hq]
  · change faceRecoveryAffine (-q.1, q.2) = _
    rw [faceRecoveryAffine_apply]
    simp only [faceTubeRecoveredWeights, abs_of_nonpos hq]

/-- Original vertex-order affine inverse weights on one of the two native face sectors. -/
def nativeFaceWeightsAffine (f : Fin 4) (b : Bool) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (faceStateWeightsCLM (faceTwoState f b)).toContinuousAffineMap.comp
    ((faceSignedRecoveryAffine b).comp planeModelInverseAffine)

/-- The actual signed original face chart recovers the same native original simplex weights
affinely. -/
theorem nativeFaceWeightsAffine_mk (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    nativeFaceWeightsAffine f x.1 (planeModelHomeomorph (faceTubeCoordinates δ x)) =
      (faceTubePiecesOriginal f δ x).2.weights := by
  have hsign : if x.1 then (faceTubeCoordinates δ x).1 ≤ 0 else 0 ≤ (faceTubeCoordinates δ x).1 :=
    by
    rcases x with ⟨b, z⟩
    cases b <;> simp [faceTubeCoordinates, z.val.weights_nonneg 3]
  change faceStateWeightsCLM (faceTwoState f x.1) (faceSignedRecoveryAffine x.1
    (planeModelInverseAffine (planeModelHomeomorph (faceTubeCoordinates δ x)))) = _
  rw [← planeModelHomeomorph_symm_apply, Homeomorph.symm_apply_apply,
    faceSignedRecoveryAffine_eq x.1 _ hsign, faceTubeCoordinates_recover]
  exact faceStateWeightsCLM_apply (faceTwoState f x.1) x.2.val

end TauCeti.FigureEight
