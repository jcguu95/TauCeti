/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceStateLift

/-!
# Closedness of the actual original face-equivalence relation

Every original equivalence path has a finite native coordinate-state witness
with a fixed set of original zero vertices. The relation is therefore a finite
union of closed coordinate-equality and zero-coordinate conditions.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The native original two-simplex carrier is Hausdorff in its barycentric topology. -/
instance : T2Space OriginalPieces := by
  let : T2Space (Convexity.StdSimplex ℝ (Fin 4)) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).t2Space
  infer_instance

/-- Every actual original equivalence path has precisely a finite coordinate-state witness. -/
theorem originalEqvGen_faceStates_iff (x y : OriginalPieces) :
    Relation.EqvGen OriginalFaceIdentification x y ↔ ∃ (R : Finset (Fin 4)) (a : FaceState),
      (∀ i ∈ R, x.2.weights i = 0) ∧
      Relation.EqvGen (FaceStateIdentification R) (x.1, Equiv.refl (Fin 4)) a ∧
      faceStatePoint a x.2 = y := by
  have hid : faceStatePoint (x.1, Equiv.refl (Fin 4)) x.2 = x := by
    apply Prod.ext
    · rfl
    · exact Convexity.StdSimplex.map_id x.2
  constructor
  · intro h
    obtain ⟨a, ha, hs⟩ := (originalEqvGen_lift_states x.2 h).1 _ hid
    exact ⟨zeroVertices x.2, a, zeroVertices_weights x.2, hs, ha⟩
  · rintro ⟨R, a, hR, hs, ha⟩
    have h := faceStateEqvGen_original R x.2 hR hs
    rwa [hid, ha] at h

/-- The actual original equivalence relation is a finite union of native closed coordinate
conditions. -/
theorem originalEqvGen_relation_eq_iUnion :
    {p : OriginalPieces × OriginalPieces | Relation.EqvGen OriginalFaceIdentification p.1 p.2} =
      ⋃ (R : Finset (Fin 4)) (b : Bool) (a : FaceState),
        {p : OriginalPieces × OriginalPieces | p.1.1 = b ∧ (∀ i ∈ R, p.1.2.weights i = 0) ∧
          Relation.EqvGen (FaceStateIdentification R) (b, Equiv.refl (Fin 4)) a ∧
          faceStatePoint a p.1.2 = p.2} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨R, a, hR, hs, ha⟩ := (originalEqvGen_faceStates_iff p.1 p.2).mp h
    exact ⟨R, p.1.1, a, rfl, hR, hs, ha⟩
  · rintro ⟨R, b, a, hb, hR, hs, ha⟩
    subst b
    exact (originalEqvGen_faceStates_iff p.1 p.2).mpr ⟨R, a, hR, hs, ha⟩

/-- Each fixed admissible native coordinate-state cell is closed in the actual original product
carrier. -/
theorem isClosed_originalFaceStateCell (R : Finset (Fin 4)) (b : Bool) (a : FaceState) :
    IsClosed {p : OriginalPieces × OriginalPieces | p.1.1 = b ∧ (∀ i ∈ R, p.1.2.weights i = 0) ∧
      Relation.EqvGen (FaceStateIdentification R) (b, Equiv.refl (Fin 4)) a ∧
      faceStatePoint a p.1.2 = p.2} := by
  by_cases hs : Relation.EqvGen (FaceStateIdentification R) (b, Equiv.refl (Fin 4)) a
  · have hb : IsClosed {p : OriginalPieces × OriginalPieces | p.1.1 = b} :=
      isClosed_eq (continuous_fst.comp continuous_fst) continuous_const
    have hz : IsClosed {p : OriginalPieces × OriginalPieces | ∀ i ∈ R, p.1.2.weights i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp
          (continuous_snd.comp continuous_fst)) continuous_const
    have hp : IsClosed {p : OriginalPieces × OriginalPieces | faceStatePoint a p.1.2 = p.2} :=
      isClosed_eq ((continuous_faceStatePoint a).comp (continuous_snd.comp continuous_fst))
        continuous_snd
    simpa only [hs, true_and, ← Set.ofPred_and] using hb.inter (hz.inter hp)
  · simpa only [hs, false_and, and_false, Set.ofPred_false] using (isClosed_empty :
      IsClosed (∅ : Set (OriginalPieces × OriginalPieces)))

/-- The actual original prescribed-face equivalence relation is closed in its native compact product
carrier. -/
theorem isClosed_originalEqvGen :
    IsClosed {p : OriginalPieces × OriginalPieces | Relation.EqvGen OriginalFaceIdentification p.1
      p.2} := by
  rw [originalEqvGen_relation_eq_iUnion]
  exact isClosed_iUnion_of_finite fun R => isClosed_iUnion_of_finite fun b =>
    isClosed_iUnion_of_finite fun a => isClosed_originalFaceStateCell R b a

end TauCeti.FigureEight
