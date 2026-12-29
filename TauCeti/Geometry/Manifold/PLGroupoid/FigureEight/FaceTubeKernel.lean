/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTubeCoordinates

/-!
# Exact original kernel of the actual signed face-seam coordinates

Matching signed normal and tangential coordinates recover the same native
simplex. Opposite tetrahedron tags then force a zero missing weight, and the
prescribed original face gluing identifies their actual original quotient
points. No replacement two-half-space carrier is assumed.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The first actual face state retains the original missing weight at the prescribed missing
vertex. -/
theorem faceTwoState_missing_weights (f : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 4)) :
    (faceStatePoint (faceTwoState f false) z).2.weights f = z.weights 3 := by
  have hw := faceStatePoint_weights (faceTwoState f false) z 3
  rw [faceTwoState_false_missing] at hw
  exact hw

/-- The actual original face quotient identifies both native states exactly on the prescribed zero
face. -/
theorem originalQuotient_faceTwoState_zero (f : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 4))
    (hz : z.weights 3 = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (faceTwoState f
      false) z) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (faceTwoState
        f true) z) := by
  have h := originalQuotient_mk_faceMap f (faceStatePoint (faceTwoState f false) z).2
    ((faceTwoState_missing_weights f z).trans hz)
  have hc := Convexity.StdSimplex.map_comp z (faceTubeOrder f) (facePerm f)
  change z.map ((faceTubeOrder f).trans (facePerm f)) = (z.map (faceTubeOrder f)).map (facePerm f)
    at hc
  change Quotient.mk _ (false, z.map (faceTubeOrder f)) =
    Quotient.mk _ (true, z.map ((faceTubeOrder f).trans (facePerm f)))
  rw [hc]
  exact h

/-- Equal actual signed face coordinates imply equality in the unchanged original face quotient
kernel. -/
theorem faceTubeCoordinates_complete (f : Fin 4) (δ : ℝ) {x y : FaceTubePieces δ}
    (h : faceTubeCoordinates δ x = faceTubeCoordinates δ y) : faceTubeSetoid f δ x y := by
  obtain ⟨b, z⟩ := x
  obtain ⟨d, w⟩ := y
  have he := faceTubeCoordinates_base_eq δ h
  change z = w at he
  subst w
  cases b <;> cases d
  · rfl
  · have hn := congrArg Prod.fst h
    change z.val.weights 3 = -z.val.weights 3 at hn
    exact originalQuotient_faceTwoState_zero f z.val (by linarith)
  · have hn := congrArg Prod.fst h
    change -z.val.weights 3 = z.val.weights 3 at hn
    exact (originalQuotient_faceTwoState_zero f z.val (by linarith)).symm
  · rfl

/-- The signed face coordinate kernel is exactly the actual full original face quotient kernel. -/
theorem faceTubeCoordinates_kernel (f : Fin 4) (δ : ℝ) (x y : FaceTubePieces δ) :
    faceTubeCoordinates δ x = faceTubeCoordinates δ y ↔ faceTubeSetoid f δ x y := by
  constructor
  · exact faceTubeCoordinates_complete f δ
  · intro h
    exact originalEqvGen_faceTube_coordinates f δ x y ((faceTubeSetoid_iff f δ x y).mp h)

/-- Actual signed face coordinates are injective on the quotient by the unchanged original kernel.
-/
theorem faceTubeQuotientCoordinates_injective (f : Fin 4) (δ : ℝ) :
    Function.Injective (faceTubeQuotientCoordinates f δ) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      intro h
      exact Quotient.sound ((faceTubeCoordinates_kernel f δ a b).mp h)

/-- Genuine signed normal and tangential coordinates on the actual original face-tube image. -/
def originalFaceTubeCoordinates (f : Fin 4) (δ : ℝ) :
    OriginalFaceTube f δ → ℝ × (Fin 2 → ℝ) :=
  faceTubeQuotientCoordinates f δ ∘ (originalFaceTubeHomeomorph f δ).symm

/-- The actual original face-tube coordinates are continuous in their genuine open-subspace
topology. -/
theorem continuous_originalFaceTubeCoordinates (f : Fin 4) (δ : ℝ) :
    Continuous (originalFaceTubeCoordinates f δ) :=
  (continuous_faceTubeQuotientCoordinates f δ).comp (originalFaceTubeHomeomorph f δ).symm.continuous

end TauCeti.FigureEight
