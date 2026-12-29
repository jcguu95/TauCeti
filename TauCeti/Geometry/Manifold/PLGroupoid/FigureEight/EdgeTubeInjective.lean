/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeOrigin

/-!
# Exact original kernel of the native edge coordinates

Equal native plane coordinates determine the same sector, a genuine adjacent
face crossing, or the actual edge origin. Each case is identified in the
unchanged original quotient, giving injective coordinates on the native tube
quotient rather than on a replacement abstract fan.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Matching coordinates in adjacent native sectors give the prescribed actual original face
identification. -/
theorem originalQuotient_edgeSector_adjacent (c : Fin 2) (n : Fin 6)
    (x y : Convexity.StdSimplex ℝ (Fin 4)) (hx : edgeSectorOrderedWeights c n x 2 = 0)
    (h : edgeSectorCoordinates c n x = edgeSectorCoordinates c (n + 1) y) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) ((edgeCycleSector c n).1, x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) ((edgeCycleSector c (n +
        1)).1, y) := by
  have he := edgeSectorCoordinates_injective c (n + 1)
    ((edgeSectorCrossSimplex_coordinates c n x hx).symm.trans h)
  rw [← he]
  exact originalQuotient_mk_edgeSectorCross c n x hx

/-- Zero native transverse coordinates force both actual ordered transverse weights to vanish. -/
theorem edgeCycleState_zero_transverse (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4))
    (h : ![edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 2,
      edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 3] = 0) :
    z.weights 2 = 0 ∧ z.weights 3 = 0 := by
  have hp : (edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2).2 = 0 := by
    change edgeFanLinearMap n ![_, _] = 0
    rw [h]
    ext k
    simp [edgeFanLinearMap]
  have hs := edgeCycleStateCoordinates_radius c n z
  rw [hp] at hs
  simp [edgeFanGauge] at hs
  have h2 := z.weights_nonneg 2
  have h3 := z.weights_nonneg 3
  constructor <;> linarith

/-- Equal coordinates at the actual edge origin give an actual original quotient equality. -/
theorem originalQuotient_edgeCycleState_origin_eq (c : Fin 2) (n m : Fin 6)
    (z w : Convexity.StdSimplex ℝ (Fin 4))
    (h : edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 =
      edgeSectorCoordinates c m (faceStatePoint (edgeCycleState c m) w).2)
    (hz : ![edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 2,
      edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 3] = 0)
    (hw : ![edgeSectorOrderedWeights c m (faceStatePoint (edgeCycleState c m) w).2 2,
      edgeSectorOrderedWeights c m (faceStatePoint (edgeCycleState c m) w).2 3] = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (edgeCycleState
      c n) z) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint
        (edgeCycleState c m) w) := by
  obtain ⟨hz2, hz3⟩ := edgeCycleState_zero_transverse c n z hz
  obtain ⟨hw2, hw3⟩ := edgeCycleState_zero_transverse c m w hw
  have he := edgeCycleState_origin_simplex_eq c n m z w h hz2 hz3 hw2 hw3
  rw [← he]
  exact (originalQuotient_edgeCycleState_origin_zero c n z hz2 hz3).trans
    (originalQuotient_edgeCycleState_origin_zero c m z hz2 hz3).symm

/-- The actual native edge coordinate kernel is contained in the unchanged original face quotient
kernel. -/
theorem originalQuotient_edgeCycleState_coordinates_eq (c : Fin 2) (n m : Fin 6)
    (z w : Convexity.StdSimplex ℝ (Fin 4))
    (h : edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 =
      edgeSectorCoordinates c m (faceStatePoint (edgeCycleState c m) w).2) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (edgeCycleState
      c n) z) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint
        (edgeCycleState c m) w) := by
  let x := (faceStatePoint (edgeCycleState c n) z).2
  let y := (faceStatePoint (edgeCycleState c m) w).2
  have hx : ∀ k, 0 ≤ (![edgeSectorOrderedWeights c n x 2, edgeSectorOrderedWeights c n x 3] : Fin 2
    → ℝ) k := by
    intro k; fin_cases k <;> exact x.weights_nonneg _
  have hy : ∀ k, 0 ≤ (![edgeSectorOrderedWeights c m y 2, edgeSectorOrderedWeights c m y 3] : Fin 2
    → ℝ) k := by
    intro k; fin_cases k <;> exact y.weights_nonneg _
  have hp := congrArg Prod.snd h
  rcases edgeFanLinear_fiber n m _ _ hx hy hp with hs | hn | hm | ho
  · obtain ⟨rfl, _⟩ := hs
    have he := edgeSectorCoordinates_injective c n h
    exact congrArg (fun t => Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification)
      ((edgeCycleSector c n).1, t)) he
  · obtain ⟨rfl, h0, _, _⟩ := hn
    exact originalQuotient_edgeSector_adjacent c n x y h0 h
  · obtain ⟨rfl, h0, _, _⟩ := hm
    exact (originalQuotient_edgeSector_adjacent c m y x h0 h.symm).symm
  · exact originalQuotient_edgeCycleState_origin_eq c n m z w h ho.1 ho.2

/-- Equal actual tube coordinates are precisely equalities in the unchanged original kernel. -/
theorem edgeTubeCoordinates_kernel (c : Fin 2) (δ l r : ℝ) (x y : EdgeTubePieces δ l r) :
    edgeTubeCoordinates c δ l r x = edgeTubeCoordinates c δ l r y ↔ edgeTubeSetoid c δ l r x y := by
  constructor
  · exact originalQuotient_edgeCycleState_coordinates_eq c x.1 y.1 x.2.val y.2.val
  · intro h
    exact originalEqvGen_edgeTube_coordinates c δ l r ((edgeTubeSetoid_iff c δ l r x y).mp h) x y
      rfl rfl

/-- Native coordinates are injective on the quotient by the unchanged original face kernel. -/
theorem edgeTubeQuotientCoordinates_injective (c : Fin 2) (δ l r : ℝ) :
    Function.Injective (edgeTubeQuotientCoordinates c δ l r) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      intro h
      exact Quotient.sound ((edgeTubeCoordinates_kernel c δ l r a b).mp h)

end TauCeti.FigureEight
