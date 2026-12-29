/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceStateLift
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Edges

/-!
# Actual two-state systems at the original inherited face seams

The missing native coordinate is numbered three. Its actual original vertex
is the prescribed face index, and the second state uses the same original
face permutation. Full original face paths remain in this actual two-state
family whenever the other three original weights are nonzero.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Original vertex ordering with the face's missing vertex in the native fourth coordinate. -/
def faceTubeOrder (f : Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 3 f

/-- The two actual original states across one prescribed inherited face. -/
def faceTwoState (f : Fin 4) (b : Bool) : FaceState :=
  (b, if b then (faceTubeOrder f).trans (facePerm f) else faceTubeOrder f)

/-- The actual two-state family for one original inherited face seam. -/
def faceTwoStateFamily (f : Fin 4) : Finset FaceState := Finset.univ.image (faceTwoState f)

/-- Both actual original face states belong to their native family. -/
theorem faceTwoState_mem (f : Fin 4) (b : Bool) : faceTwoState f b ∈ faceTwoStateFamily f :=
  Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩

/-- The first actual face state has exactly the prescribed original missing-face vertex. -/
theorem faceTwoState_false_missing (f : Fin 4) : (faceTwoState f false).2 3 = f := by
  simp [faceTwoState, faceTubeOrder]

/-- Every admissible forward crossing of an actual native face state stays in the same two states. -/
theorem faceTwoState_forward (f g : Fin 4) (b : Bool) (hb : (faceTwoState f b).1 = false)
    (hg : g = (faceTwoState f b).2 3) :
    ∃ d : Bool, (faceTwoState f d).1 = true ∧
      ∀ i, (faceTwoState f d).2 i = facePerm g ((faceTwoState f b).2 i) := by
  revert f g b
  decide

/-- Every admissible backward crossing of an actual native face state stays in the same two states. -/
theorem faceTwoState_backward (f g : Fin 4) (b : Bool) (hb : (faceTwoState f b).1 = true)
    (hg : targetFace g = (faceTwoState f b).2 3) :
    ∃ d : Bool, (faceTwoState f d).1 = false ∧
      ∀ i, (faceTwoState f d).2 i = (facePerm g).symm ((faceTwoState f b).2 i) := by
  revert f g b
  decide

/-- An original zero face preserves the actual two-state family in both crossing directions. -/
theorem faceTwoStateFamily_face (f g : Fin 4) (e : Equiv.Perm (Fin 4))
    (hg : e.symm g ∈ ({3} : Finset (Fin 4))) :
    (false, e) ∈ faceTwoStateFamily f ↔ (true, e.trans (facePerm g)) ∈ faceTwoStateFamily f := by
  have hf : g = e 3 := by
    have hh : e.symm g = 3 := by simpa using hg
    rw [← hh, Equiv.apply_symm_apply]
  constructor
  · intro hmem
    obtain ⟨b, _, hn⟩ := Finset.mem_image.mp hmem
    have hb := congrArg (fun a : FaceState => a.1) hn
    have he := congrArg (fun a : FaceState => a.2) hn
    obtain ⟨d, hd, hdi⟩ := faceTwoState_forward f g b hb (by rw [he]; exact hf)
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, Prod.ext hd (Equiv.ext ?_)⟩
    intro i
    simpa [he] using hdi i
  · intro hmem
    obtain ⟨b, _, hn⟩ := Finset.mem_image.mp hmem
    have hb := congrArg (fun a : FaceState => a.1) hn
    have he := congrArg (fun a : FaceState => a.2) hn
    have ht : targetFace g = (faceTwoState f b).2 3 := by
      rw [he]
      change targetFace g = facePerm g (e 3)
      rw [← hf, facePerm_missing_face]
    obtain ⟨d, hd, hdi⟩ := faceTwoState_backward f g b hb ht
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, Prod.ext hd (Equiv.ext ?_)⟩
    intro i
    simpa [he] using hdi i

/-- Every allowed finite-state generator preserves the actual two-state face family. -/
theorem faceStateIdentification_twoFamily (f : Fin 4) (R : Finset (Fin 4))
    (hR : R ⊆ {3}) {a b : FaceState} (h : FaceStateIdentification R a b) :
    a ∈ faceTwoStateFamily f ↔ b ∈ faceTwoStateFamily f := by
  cases h with
  | glue g e onFace => exact faceTwoStateFamily_face f g e (hR onFace)

/-- Full admissible finite-state paths stay in the actual two-state original face family. -/
theorem faceStateEqvGen_twoFamily (f : Fin 4) (R : Finset (Fin 4)) (hR : R ⊆ {3})
    {a b : FaceState} (h : Relation.EqvGen (FaceStateIdentification R) a b) :
    a ∈ faceTwoStateFamily f ↔ b ∈ faceTwoStateFamily f := by
  induction h with
  | rel a b h => exact faceStateIdentification_twoFamily f R hR h
  | refl => rfl
  | symm a b h ih => exact ih.symm
  | trans a b d hab hbd ihab ihbd => exact ihab.trans ihbd

/-- Every actual original path from a native face state ends in one of its same two actual states. -/
theorem originalEqvGen_faceTwoStates (f : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 4))
    (hz : zeroVertices z ⊆ {3}) (b : Bool) (y : OriginalPieces)
    (h : Relation.EqvGen OriginalFaceIdentification (faceStatePoint (faceTwoState f b) z) y) :
    ∃ d : Bool, faceStatePoint (faceTwoState f d) z = y := by
  obtain ⟨a, ha, hab⟩ := (originalEqvGen_lift_states z h).1 (faceTwoState f b) rfl
  have hm := (faceStateEqvGen_twoFamily f (zeroVertices z) hz hab).mp (faceTwoState_mem f b)
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hm
  exact ⟨d, hd ▸ ha⟩

end TauCeti.FigureEight
