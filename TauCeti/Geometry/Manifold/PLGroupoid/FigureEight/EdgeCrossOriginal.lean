/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeAdjacency

/-!
# Actual original quotient identities for native edge crossings

Forward and backward native exit crossings use precisely the original affine
face generators in the unchanged original quotient. They also give the closing
six-sector seam, retaining the native simplex point rather than an abstract fan.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every original inverse affine face gluing is an actual equality in the unchanged original
quotient. -/
theorem originalQuotient_mk_inverseFaceMap (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : x.weights (targetFace f) = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (true, x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
        (false, x.map (facePerm f).symm) := by
  apply Quotient.sound
  apply Relation.EqvGen.symm
  apply Relation.EqvGen.rel
  apply OriginalFaceIdentification.glue f
  · have hp : (facePerm f).symm (targetFace f) = f := by
      rw [← facePerm_missing_face, Equiv.symm_apply_apply]
    have hw := Finsupp.mapDomain_apply_of_injective (facePerm f).symm.injective x.weights
      (targetFace f)
    change (x.map (facePerm f).symm).weights ((facePerm f).symm (targetFace f)) =
      x.weights (targetFace f) at hw
    rw [hp, hx] at hw
    exact hw
  · intro i
    have hw := Finsupp.mapDomain_apply_of_injective (facePerm f).symm.injective x.weights (facePerm
      f i)
    change (x.map (facePerm f).symm).weights ((facePerm f).symm (facePerm f i)) =
      x.weights (facePerm f i) at hw
    simpa only [Equiv.symm_apply_apply] using hw.symm

/-- Each prescribed native exit crossing is exactly an original quotient gluing in either direction.
-/
theorem originalQuotient_mk_edgeSectorCross (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (hx : edgeSectorOrderedWeights c n x 2 = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) ((edgeCycleSector c n).1, x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
        ((edgeCycleSector c (n + 1)).1, edgeSectorCrossSimplex c n x) := by
  change x.weights (edgeSectorOrder c n 2) = 0 at hx
  rw [edgeCycleSector_cross_bool]
  cases hb : (edgeCycleSector c n).1
  · simp only [Bool.not_false]
    change Quotient.mk _ (false, x) = Quotient.mk _ (true, x.map (edgeSectorCrossPermutation c n))
    rw [edgeSectorCrossPermutation_false c n hb]
    exact originalQuotient_mk_faceMap (edgeSectorOrder c n 2) x hx
  · simp only [Bool.not_true]
    change Quotient.mk _ (true, x) = Quotient.mk _ (false, x.map (edgeSectorCrossPermutation c n))
    rw [edgeSectorCrossPermutation_true c n hb]
    apply originalQuotient_mk_inverseFaceMap (targetFace (edgeSectorOrder c n 2)) x
    simpa [targetFace] using hx

end TauCeti.FigureEight
