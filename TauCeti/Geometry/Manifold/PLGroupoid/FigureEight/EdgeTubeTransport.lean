/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeQuotient
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeAdjacency

/-!
# Actual native edge-tube coordinate transport

The original face generators transport native tube points to actual adjacent
sectors. Their ordered longitudinal and plane coordinates agree on the original
glued face, rather than merely on the auxiliary abstract fan.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual native plane and longitudinal coordinates of the original tube pieces. -/
def edgeTubeCoordinates (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) : ℝ × (Fin 2 → ℝ) :=
  edgeSectorCoordinates c x.1 (edgeTubePiecesOriginal c δ l r x).2

/-- An original zero face in an actual edge tube is one of its native transverse faces. -/
theorem edgeTube_face_transverse (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (z : edgeBaseTube δ l r) (f : Fin 4)
    (hf : (faceStatePoint (edgeCycleState c n) z.val).2.weights f = 0) :
    f = (edgeCycleState c n).2 2 ∨ f = (edgeCycleState c n).2 3 := by
  have hw := faceStatePoint_weights (edgeCycleState c n) z.val ((edgeCycleState c n).2.symm f)
  simp only [Equiv.apply_symm_apply] at hw
  have hz : z.val.weights ((edgeCycleState c n).2.symm f) = 0 := hw.symm.trans hf
  have ht := edgeBaseTube_zeroVertices δ l r z (by simpa [zeroVertices] using hz)
  have ht' : (edgeCycleState c n).2.symm f = 2 ∨ (edgeCycleState c n).2.symm f = 3 := by
    simpa using ht
  rcases ht' with ht' | ht'
  · left; rw [← ht', Equiv.apply_symm_apply]
  · right; rw [← ht', Equiv.apply_symm_apply]

/-- Every forward original face generator transports an actual native tube to an adjacent actual
sector. -/
theorem edgeTube_forward_adjacent (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (z : edgeBaseTube δ l r) (f : Fin 4) (a b : Convexity.StdSimplex ℝ (Fin 4))
    (onFace : a.weights f = 0) (coordinates : ∀ i, b.weights (facePerm f i) = a.weights i)
    (hx : faceStatePoint (edgeCycleState c n) z.val = (false, a)) :
    ∃ m : Fin 6, faceStatePoint (edgeCycleState c m) z.val = (true, b) ∧
      ((m = n + 1 ∧ f = edgeSectorOrder c n 2) ∨ (n = m + 1 ∧ f = edgeSectorOrder c n 3)) := by
  have hb : (edgeCycleState c n).1 = false := congrArg (fun x : OriginalPieces => x.1) hx
  have he := congrArg (fun x : OriginalPieces => x.2) hx
  have hf := edgeTube_face_transverse c n δ l r z f (by rw [he]; exact onFace)
  obtain ⟨m, hm, hmi, hadj⟩ := edgeCycleState_forward_adjacent c n f hb hf
  have hs : edgeCycleState c m = (true, (edgeCycleState c n).2.trans (facePerm f)) := by
    apply Prod.ext
    · exact hm
    · exact Equiv.ext hmi
  refine ⟨m, ?_, hadj⟩
  rw [hs]
  exact (originalFace_forward_state f a b z.val onFace coordinates (edgeCycleState c n).2 he).1

/-- The actual next native state's simplex is exactly the prescribed exit-face transport. -/
theorem edgeCycleStateSimplex_next (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) :
    (faceStatePoint (edgeCycleState c (n + 1)) z).2 =
      edgeSectorCrossSimplex c n (faceStatePoint (edgeCycleState c n) z).2 := by
  have hp : (edgeCycleState c (n + 1)).2 =
      (edgeCycleState c n).2.trans (edgeSectorCrossPermutation c n) := by
    ext i
    revert c n i
    decide
  change z.map (edgeCycleState c (n + 1)).2 =
    (z.map (edgeCycleState c n).2).map (edgeSectorCrossPermutation c n)
  rw [← Convexity.StdSimplex.map_comp]
  change z.map (edgeCycleState c (n + 1)).2 =
    z.map ((edgeCycleState c n).2.trans (edgeSectorCrossPermutation c n))
  rw [hp]

/-- Original zero-face coordinates agree on the actual next or previous native edge sector. -/
theorem edgeCycleState_face_coordinates (c : Fin 2) (n m : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (f : Fin 4)
    (onFace : (faceStatePoint (edgeCycleState c n) z).2.weights f = 0)
    (hadj : (m = n + 1 ∧ f = edgeSectorOrder c n 2) ∨
      (n = m + 1 ∧ f = edgeSectorOrder c n 3)) :
    edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 =
      edgeSectorCoordinates c m (faceStatePoint (edgeCycleState c m) z).2 := by
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [edgeCycleStateSimplex_next]
    exact edgeSectorCrossSimplex_coordinates c n _ onFace
  · have hs := edgeSectorCrossSimplex_orderedWeights c m (faceStatePoint (edgeCycleState c m) z).2 3
    rw [← edgeCycleStateSimplex_next] at hs
    have he : edgeSectorOrderedWeights c m (faceStatePoint (edgeCycleState c m) z).2 2 = 0 := by
      simpa using hs.symm.trans onFace
    rw [edgeCycleStateSimplex_next]
    exact (edgeSectorCrossSimplex_coordinates c m _ he).symm

/-- Every original face generator agrees on the actual native tube coordinates. -/
theorem originalFaceIdentification_edgeTube_coordinates (c : Fin 2) (δ l r : ℝ)
    {a b : OriginalPieces} (h : OriginalFaceIdentification a b) :
    ∀ x y : EdgeTubePieces δ l r, edgeTubePiecesOriginal c δ l r x = a →
      edgeTubePiecesOriginal c δ l r y = b → edgeTubeCoordinates c δ l r x = edgeTubeCoordinates c δ
        l r y := by
  cases h with
  | glue f a b onFace coordinates =>
    rintro ⟨n, z⟩ ⟨m, w⟩ hx hy
    obtain ⟨k, hk, hadj⟩ := edgeTube_forward_adjacent c n δ l r z f a b onFace coordinates hx
    have hkw : (⟨k, z⟩ : EdgeTubePieces δ l r) = ⟨m, w⟩ :=
      edgeTubePiecesOriginal_injective c δ l r (hk.trans hy.symm)
    have hf : (faceStatePoint (edgeCycleState c n) z.val).2.weights f = 0 := by
      have he := congrArg (fun x : OriginalPieces => x.2) hx
      change (faceStatePoint (edgeCycleState c n) z.val).2 = a at he
      rw [he]; exact onFace
    have hc : edgeTubeCoordinates c δ l r ⟨n, z⟩ = edgeTubeCoordinates c δ l r ⟨k, z⟩ := by
      change edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z.val).2 =
        edgeSectorCoordinates c k (faceStatePoint (edgeCycleState c k) z.val).2
      exact edgeCycleState_face_coordinates c n k z.val f hf hadj
    exact hc.trans (congrArg (edgeTubeCoordinates c δ l r) hkw)

end TauCeti.FigureEight
