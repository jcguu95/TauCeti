/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceStates

/-!
# Lifting original face paths to finite native coordinate states

The zero-coordinate set is fixed in the original native simplex. Original face
paths lift in both directions without changing this base point.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The original zero vertices used by the finite coordinate-state system. -/
def zeroVertices (x : Convexity.StdSimplex ℝ (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => x.weights i = 0)

/-- Every fixed zero vertex is an actual original zero barycentric coordinate. -/
theorem zeroVertices_weights (x : Convexity.StdSimplex ℝ (Fin 4)) (i : Fin 4)
    (hi : i ∈ zeroVertices x) : x.weights i = 0 := by
  simpa [zeroVertices] using hi

/-- A prescribed original forward face gluing lifts from any native permutation state. -/
theorem originalFace_forward_state (f : Fin 4) (x y z : Convexity.StdSimplex ℝ (Fin 4))
    (onFace : x.weights f = 0) (coordinates : ∀ j, y.weights (facePerm f j) = x.weights j)
    (e : Equiv.Perm (Fin 4)) (he : z.map e = x) :
    faceStatePoint (true, e.trans (facePerm f)) z = (true, y) ∧
      Relation.EqvGen (FaceStateIdentification (zeroVertices z)) (false, e)
        (true, e.trans (facePerm f)) := by
  have hy : y = simplexFaceMap f x := by
    apply Convexity.StdSimplex.ext
    ext j
    obtain ⟨i, rfl⟩ := (facePerm f).surjective j
    rw [simplexFaceMap_weights]
    exact coordinates i
  constructor
  · apply Prod.ext
    · rfl
    · change z.map (e.trans (facePerm f)) = y
      rw [hy, ← he]
      exact Convexity.StdSimplex.map_comp z e (facePerm f)
  · apply Relation.EqvGen.rel
    apply FaceStateIdentification.glue f e
    have hw := faceStatePoint_weights (false, e) z (e.symm f)
    simp only [faceStatePoint, Equiv.apply_symm_apply] at hw
    have hz : z.weights (e.symm f) = 0 := hw.symm.trans (by rw [he]; exact onFace)
    simpa [zeroVertices] using hz

/-- A prescribed original backward face gluing lifts from any native permutation state. -/
theorem originalFace_backward_state (f : Fin 4) (x y z : Convexity.StdSimplex ℝ (Fin 4))
    (onFace : x.weights f = 0) (coordinates : ∀ j, y.weights (facePerm f j) = x.weights j)
    (e : Equiv.Perm (Fin 4)) (he : z.map e = y) :
    faceStatePoint (false, e.trans (facePerm f).symm) z = (false, x) ∧
      Relation.EqvGen (FaceStateIdentification (zeroVertices z)) (true, e)
        (false, e.trans (facePerm f).symm) := by
  let p := e.trans (facePerm f).symm
  have hp : p.trans (facePerm f) = e := by
    ext i
    simp [p]
  have hy : (z.map p).map (facePerm f) = y := by
    rw [← Convexity.StdSimplex.map_comp z p (facePerm f)]
    change z.map (p.trans (facePerm f)) = y
    rw [hp]
    exact he
  have hx : z.map p = x := by
    apply Convexity.StdSimplex.ext
    ext j
    rw [← coordinates j, ← hy]
    exact (Finsupp.mapDomain_apply_of_injective (facePerm f).injective (z.map p).weights j).symm
  constructor
  · exact Prod.ext rfl hx
  · apply Relation.EqvGen.symm
    have hg : FaceStateIdentification (zeroVertices z) (false, p) (true, p.trans (facePerm f)) := by
      apply FaceStateIdentification.glue f p
      have hw := faceStatePoint_weights (false, p) z (p.symm f)
      simp only [faceStatePoint, Equiv.apply_symm_apply] at hw
      have hz : z.weights (p.symm f) = 0 := hw.symm.trans (by rw [hx]; exact onFace)
      simpa [zeroVertices] using hz
    rw [hp] at hg
    exact Relation.EqvGen.rel _ _ hg

/-- Each original face generator lifts in both directions in the finite native coordinate system. -/
theorem originalFaceIdentification_lift_states (z : Convexity.StdSimplex ℝ (Fin 4))
    {x y : OriginalPieces} (h : OriginalFaceIdentification x y) :
    (∀ a : FaceState, faceStatePoint a z = x → ∃ b : FaceState,
      faceStatePoint b z = y ∧ Relation.EqvGen (FaceStateIdentification (zeroVertices z)) a b) ∧
    (∀ b : FaceState, faceStatePoint b z = y → ∃ a : FaceState,
      faceStatePoint a z = x ∧ Relation.EqvGen (FaceStateIdentification (zeroVertices z)) b a) := by
  cases h with
  | glue f x y onFace coordinates =>
    constructor
    · rintro ⟨b, e⟩ ha
      cases b
      · exact ⟨(true, e.trans (facePerm f)), originalFace_forward_state f x y z onFace coordinates e
          (congrArg (fun p : OriginalPieces => p.2) ha)⟩
      · have hb := congrArg (fun p : OriginalPieces => p.1) ha
        cases hb
    · rintro ⟨b, e⟩ hb
      cases b
      · have ha := congrArg (fun p : OriginalPieces => p.1) hb
        cases ha
      · exact ⟨(false, e.trans (facePerm f).symm), originalFace_backward_state f x y z onFace
        coordinates e
          (congrArg (fun p : OriginalPieces => p.2) hb)⟩

/-- Every original face-equivalence path lifts in both directions, with the same native base point.
-/
theorem originalEqvGen_lift_states (z : Convexity.StdSimplex ℝ (Fin 4))
    {x y : OriginalPieces} (h : Relation.EqvGen OriginalFaceIdentification x y) :
    (∀ a : FaceState, faceStatePoint a z = x → ∃ b : FaceState,
      faceStatePoint b z = y ∧ Relation.EqvGen (FaceStateIdentification (zeroVertices z)) a b) ∧
    (∀ b : FaceState, faceStatePoint b z = y → ∃ a : FaceState,
      faceStatePoint a z = x ∧ Relation.EqvGen (FaceStateIdentification (zeroVertices z)) b a) := by
  induction h with
  | rel _ _ h => exact originalFaceIdentification_lift_states z h
  | refl _ =>
    constructor <;> intro a ha <;> exact ⟨a, ha, Relation.EqvGen.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ihxy ihyw =>
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := ihxy.1 a ha
      obtain ⟨c, hc, hbc⟩ := ihyw.1 b hb
      exact ⟨c, hc, Relation.EqvGen.trans _ _ _ hab hbc⟩
    · intro c hc
      obtain ⟨b, hb, hcb⟩ := ihyw.2 c hc
      obtain ⟨a, ha, hba⟩ := ihxy.2 b hb
      exact ⟨a, ha, Relation.EqvGen.trans _ _ _ hcb hba⟩

end TauCeti.FigureEight
