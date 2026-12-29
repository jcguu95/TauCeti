/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyRepresentatives

/-!
# Original affine weights in the actual native model

The genuine affine common-model inverse and original determinant-one fan
recovery reconstruct all four original vertex weights, in their original order.
The actual body chart has this affine recovery at every representative.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Original vertex-order affine recovery of native sector weights from real model coordinates. -/
def nativeSectorWeightsAffine (c : Fin 2) (n : Fin 6) :
    ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  (ContinuousLinearMap.pi (fun k : Fin 4 =>
    ContinuousLinearMap.proj ((edgeSectorPermutation c n).symm k))).toContinuousAffineMap.comp
      ((nativeSectorRecoveryAffine n).comp planeModelInverseAffine)

/-- The genuine native affine inverse recovers original vertex-order sector weights. -/
theorem nativeSectorWeightsAffine_apply (c : Fin 2) (n : Fin 6) (q : (ℝ × ℝ) × ℝ) :
    nativeSectorWeightsAffine c n q = fun k => edgeSectorRecoveredWeights n
      (planeModelHomeomorph.symm q) ((edgeSectorPermutation c n).symm k) := by
  funext k
  change nativeSectorRecoveryAffine n (planeModelInverseAffine q) ((edgeSectorPermutation c n).symm
    k) = _
  rw [nativeSectorRecoveryAffine_apply, ← planeModelHomeomorph_symm_apply]

/-- Native affine original-weight recovery is the exact left inverse of the original simplex chart
in the common model. -/
theorem nativeSectorWeightsAffine_left_inv (c : Fin 2) (n : Fin 6) (x : Convexity.StdSimplex ℝ (Fin
    4)) :
    nativeSectorWeightsAffine c n (planeModelHomeomorph (edgeSectorCoordinates c n x)) = x.weights
      := by
  rw [nativeSectorWeightsAffine_apply, Homeomorph.symm_apply_apply, edgeSectorCoordinates_recover]
  funext k
  change x.weights (edgeSectorPermutation c n ((edgeSectorPermutation c n).symm k)) = x.weights k
  rw [Equiv.apply_symm_apply]

/-- Every genuine original-sector inverse-weight branch is PL on every real native model-coordinate
subset. -/
theorem isPLOn_nativeSectorWeightsAffine (c : Fin 2) (n : Fin 6) (s : Set ((ℝ × ℝ) × ℝ)) :
    TauCeti.IsPLOn (nativeSectorWeightsAffine c n) s :=
  TauCeti.isPLOn_continuousAffineMap _ s

/-- The actual native body chart recovers exactly the same original simplex weights by a genuine
affine map. -/
theorem nativeBodyChart_recoveredWeights (b : Bool) (p : CoreBody b) (x : truncatedTetrahedron)
    (hp : x.val ∈ positiveTetrahedron) (ht : x.val ∈ openCoreTetrahedron) :
    nativeSectorWeightsAffine 0 0
      (nativeInteriorChart (.body b p) (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b,
        x))).val = x.val.weights := by
  rw [nativeBodyChart_mk b p x hp ht]
  exact nativeSectorWeightsAffine_left_inv 0 0 x.val

end TauCeti.FigureEight
