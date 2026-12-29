/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeSectorSeams
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceStateLift

/-!
# Native finite states of the two ordered edge cycles

Each state maps the same original ordered simplex to one actual edge sector.
The native six-state family is closed under every prescribed face transition
whose original zero set avoids the ordered endpoints. Lifting actual original
face paths therefore retains precisely this family, without an assumed atlas.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Successive exit crossings interchange the two original transverse coordinate slots. -/
def edgeStateParity (n : Fin 6) : Equiv.Perm (Fin 4) :=
  if n.val % 2 = 0 then 1 else Equiv.swap 2 3

/-- One actual ordered edge-sector state, acting on the same original ordered simplex. -/
def edgeCycleState (c : Fin 2) (n : Fin 6) : FaceState :=
  ((edgeCycleSector c n).1, (edgeStateParity n).trans (edgeSectorPermutation c n))

/-- The finite family of actual native states in one prescribed six-sector edge cycle. -/
def edgeStateFamily (c : Fin 2) : Finset FaceState := Finset.univ.image (edgeCycleState c)

/-- Every prescribed native sector state belongs to its actual six-state family. -/
theorem edgeCycleState_mem (c : Fin 2) (n : Fin 6) : edgeCycleState c n ∈ edgeStateFamily c :=
  Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩

/-- Native edge-cycle states retain their actual ordered endpoint vertices. -/
theorem edgeCycleState_endpoint (c : Fin 2) (n : Fin 6) (i : Fin 2) :
    (edgeCycleState c n).2 i.castSucc.castSucc = edgeSectorOrder c n i.castSucc.castSucc := by
  revert c n i
  decide

/-- Every allowed forward face crossing has an actual native state in the same edge cycle. -/
theorem edgeCycleState_forward (c : Fin 2) (n : Fin 6) (f : Fin 4)
    (hb : (edgeCycleState c n).1 = false)
    (hf : f = (edgeCycleState c n).2 2 ∨ f = (edgeCycleState c n).2 3) :
    ∃ m : Fin 6, (edgeCycleState c m).1 = true ∧
      ∀ i, (edgeCycleState c m).2 i = facePerm f ((edgeCycleState c n).2 i) := by
  revert c n f
  decide

/-- Every allowed backward face crossing has an actual native state in the same edge cycle. -/
theorem edgeCycleState_backward (c : Fin 2) (n : Fin 6) (f : Fin 4)
    (hb : (edgeCycleState c n).1 = true)
    (hf : targetFace f = (edgeCycleState c n).2 2 ∨ targetFace f = (edgeCycleState c n).2 3) :
    ∃ m : Fin 6, (edgeCycleState c m).1 = false ∧
      ∀ i, (edgeCycleState c m).2 i = (facePerm f).symm ((edgeCycleState c n).2 i) := by
  revert c n f
  decide

/-- Every allowed native face transition preserves the actual six-state edge family. -/
theorem edgeStateFamily_face (c : Fin 2) (f : Fin 4) (e : Equiv.Perm (Fin 4))
    (h : e.symm f ∈ ({2, 3} : Finset (Fin 4))) :
    (false, e) ∈ edgeStateFamily c ↔ (true, e.trans (facePerm f)) ∈ edgeStateFamily c := by
  have hf : f = e 2 ∨ f = e 3 := by
    have hh : e.symm f = 2 ∨ e.symm f = 3 := by simpa using h
    rcases hh with hh | hh
    · left; rw [← hh, e.apply_symm_apply]
    · right; rw [← hh, e.apply_symm_apply]
  constructor
  · intro hmem
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hmem
    have hb := congrArg (fun a : FaceState => a.1) hn
    have he := congrArg (fun a : FaceState => a.2) hn
    obtain ⟨m, hm, hmi⟩ := edgeCycleState_forward c n f hb (by rw [he]; exact hf)
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, Prod.ext hm (Equiv.ext ?_)⟩
    intro i
    simpa [he] using hmi i
  · intro hmem
    obtain ⟨n, _, hn⟩ := Finset.mem_image.mp hmem
    have hb := congrArg (fun a : FaceState => a.1) hn
    have he := congrArg (fun a : FaceState => a.2) hn
    have htf : targetFace f = (edgeCycleState c n).2 2 ∨
        targetFace f = (edgeCycleState c n).2 3 := by
      rw [he]
      rcases hf with hf | hf
      · left; change targetFace f = facePerm f (e 2); rw [← hf, facePerm_missing_face]
      · right; change targetFace f = facePerm f (e 3); rw [← hf, facePerm_missing_face]
    obtain ⟨m, hm, hmi⟩ := edgeCycleState_backward c n f hb htf
    refine Finset.mem_image.mpr ⟨m, Finset.mem_univ _, Prod.ext hm (Equiv.ext ?_)⟩
    intro i
    simpa [he] using hmi i

/-- Every actual native finite-state generator preserves the ordered edge-cycle family. -/
theorem faceStateIdentification_edgeFamily (c : Fin 2) (R : Finset (Fin 4))
    (hR : R ⊆ {2, 3}) {a b : FaceState} (h : FaceStateIdentification R a b) :
    a ∈ edgeStateFamily c ↔ b ∈ edgeStateFamily c := by
  cases h with
  | glue f e onFace => exact edgeStateFamily_face c f e (hR onFace)

/-- All native finite-state paths retain the prescribed edge-cycle family when endpoints are nonzero. -/
theorem faceStateEqvGen_edgeFamily (c : Fin 2) (R : Finset (Fin 4))
    (hR : R ⊆ {2, 3}) {a b : FaceState}
    (h : Relation.EqvGen (FaceStateIdentification R) a b) :
    a ∈ edgeStateFamily c ↔ b ∈ edgeStateFamily c := by
  induction h with
  | rel a b h => exact faceStateIdentification_edgeFamily c R hR h
  | refl => rfl
  | symm a b h ih => exact ih.symm
  | trans a b d hab hbd ihab ihbd => exact ihab.trans ihbd

/-- Every original native face path from an actual edge-sector state ends in the same six-state family. -/
theorem originalEqvGen_edgeStates (c : Fin 2) (z : Convexity.StdSimplex ℝ (Fin 4))
    (hz : zeroVertices z ⊆ {2, 3}) (n : Fin 6) (y : OriginalPieces)
    (h : Relation.EqvGen OriginalFaceIdentification (faceStatePoint (edgeCycleState c n) z) y) :
    ∃ m : Fin 6, faceStatePoint (edgeCycleState c m) z = y := by
  obtain ⟨b, hb, hab⟩ := (originalEqvGen_lift_states z h).1 (edgeCycleState c n) rfl
  have hm := (faceStateEqvGen_edgeFamily c (zeroVertices z) hz hab).mp (edgeCycleState_mem c n)
  obtain ⟨m, _, heq⟩ := Finset.mem_image.mp hm
  exact ⟨m, heq ▸ hb⟩

end TauCeti.FigureEight
