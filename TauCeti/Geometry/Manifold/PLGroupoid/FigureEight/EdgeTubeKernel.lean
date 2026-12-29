/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeTransport

/-!
# Coordinates on the unchanged original edge-tube quotient

Native coordinates are constant on all original face-equivalence paths, because
the actual open tube image is saturated. They descend continuously to the same
original open quotient image; injectivity and open plane image remain separate.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- All original equivalence paths agree on actual native longitudinal and transverse tube
coordinates. -/
theorem originalEqvGen_edgeTube_coordinates (c : Fin 2) (δ l r : ℝ)
    {a b : OriginalPieces} (h : Relation.EqvGen OriginalFaceIdentification a b) :
    ∀ x y : EdgeTubePieces δ l r, edgeTubePiecesOriginal c δ l r x = a →
      edgeTubePiecesOriginal c δ l r y = b → edgeTubeCoordinates c δ l r x = edgeTubeCoordinates c δ
        l r y := by
  induction h with
  | rel _ _ h => exact originalFaceIdentification_edgeTube_coordinates c δ l r h
  | refl _ =>
    intro x y hx hy
    exact congrArg (edgeTubeCoordinates c δ l r) (edgeTubePiecesOriginal_injective c δ l r (hx.trans
      hy.symm))
  | symm _ _ _ ih =>
    intro x y hx hy
    exact (ih y x hy hx).symm
  | trans _ _ _ hab _ ihab ihbd =>
    intro x y hx hy
    have hb := (originalEqvGen_edgeTube_range c δ l r hab).mp ⟨x, hx⟩
    obtain ⟨z, hz⟩ := hb
    exact (ihab x z hx hz).trans (ihbd z y hz hy)

/-- The actual native tube-piece longitudinal and transverse coordinates are continuous. -/
theorem continuous_edgeTubeCoordinates (c : Fin 2) (δ l r : ℝ) :
    Continuous (edgeTubeCoordinates c δ l r) :=
  continuous_sigma fun n => (continuous_edgeSectorCoordinates c n).comp
    (continuous_snd.comp ((continuous_faceStatePoint (edgeCycleState c n)).comp
      continuous_subtypeVal))

/-- Native coordinates on the quotient by the unchanged original face-equivalence kernel. -/
def edgeTubeQuotientCoordinates (c : Fin 2) (δ l r : ℝ) :
    EdgeTubeQuotient c δ l r → ℝ × (Fin 2 → ℝ) :=
  Quotient.lift (edgeTubeCoordinates c δ l r) (fun x y h =>
    originalEqvGen_edgeTube_coordinates c δ l r ((edgeTubeSetoid_iff c δ l r x y).mp h) x y rfl rfl)

/-- The actual native quotient coordinates are continuous in their original-kernel quotient
topology. -/
theorem continuous_edgeTubeQuotientCoordinates (c : Fin 2) (δ l r : ℝ) :
    Continuous (edgeTubeQuotientCoordinates c δ l r) :=
  (continuous_edgeTubeCoordinates c δ l r).quotient_lift _

/-- The actual original quotient's open tube image has its native longitudinal and plane
coordinates. -/
def originalEdgeTubeCoordinates (c : Fin 2) (δ l r : ℝ) :
    OriginalEdgeTube c δ l r → ℝ × (Fin 2 → ℝ) :=
  edgeTubeQuotientCoordinates c δ l r ∘ (originalEdgeTubeHomeomorph c δ l r).symm

/-- Native coordinates are continuous on the actual original quotient's open tube image. -/
theorem continuous_originalEdgeTubeCoordinates (c : Fin 2) (δ l r : ℝ) :
    Continuous (originalEdgeTubeCoordinates c δ l r) :=
  (continuous_edgeTubeQuotientCoordinates c δ l r).comp
    (originalEdgeTubeHomeomorph c δ l r).symm.continuous

end TauCeti.FigureEight
