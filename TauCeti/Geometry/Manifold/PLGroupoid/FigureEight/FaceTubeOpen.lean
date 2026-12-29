/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTwoStates
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBodyChart

/-!
# Actual open tubes at the original inherited face seams

The three native face coordinates are bounded away from zero and below the
compact-core cutoff. The small missing coordinate gives an open native tube.
Both actual original face states embed as disjoint original tetrahedron slices,
and their full original quotient saturation is retained.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The native open simplex tube around an actual inherited face interior. -/
def faceBaseTube (δ : ℝ) : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {z | (∀ i : Fin 3, δ < z.weights i.castSucc ∧ z.weights i.castSucc < 3 / 4) ∧ z.weights 3 < δ}

/-- The actual native face tube is open in the original standard simplex. -/
theorem isOpen_faceBaseTube (δ : ℝ) : IsOpen (faceBaseTube δ) := by
  have he : faceBaseTube δ = (⋂ i : Fin 3,
      {z : Convexity.StdSimplex ℝ (Fin 4) | δ < z.weights i.castSucc ∧ z.weights i.castSucc < 3 /
        4}) ∩
        {z | z.weights 3 < δ} := by
    ext z; simp [faceBaseTube]
  rw [he]
  exact (isOpen_iInter_of_finite fun i : Fin 3 =>
    (isOpen_lt continuous_const (Convexity.StdSimplex.continuous_weights_apply ℝ i.castSucc)).inter
      (isOpen_lt (Convexity.StdSimplex.continuous_weights_apply ℝ i.castSucc)
        continuous_const)).inter
        (isOpen_lt (Convexity.StdSimplex.continuous_weights_apply ℝ 3) continuous_const)

/-- Only the actual missing coordinate can vanish in a native face tube. -/
theorem faceBaseTube_zeroVertices (δ : ℝ) (z : faceBaseTube δ) : zeroVertices z.val ⊆ {3} := by
  have hδ : 0 < δ := lt_of_le_of_lt (z.val.weights_nonneg 3) z.property.2
  have h0 : δ < z.val.weights 0 := (z.property.1 0).1
  have h1 : δ < z.val.weights 1 := (z.property.1 1).1
  have h2 : δ < z.val.weights 2 := (z.property.1 2).1
  intro i hi
  fin_cases i <;> simp [zeroVertices] at hi ⊢ <;> linarith

/-- A small native face tube lies entirely in the actual strict compact-core simplex. -/
theorem faceBaseTube_mem_openCore (δ : ℝ) (z : faceBaseTube δ) : z.val ∈ openCoreTetrahedron := by
  have hδ : δ < 3 / 4 := (z.property.1 0).1.trans (z.property.1 0).2
  intro i
  fin_cases i
  · exact (z.property.1 0).2
  · exact (z.property.1 1).2
  · exact (z.property.1 2).2
  · exact z.property.2.trans hδ

/-- Each actual face state is an affine homeomorphism of the same native simplex. -/
def faceTwoStateSimplexHomeomorph (f : Fin 4) (b : Bool) :
    Convexity.StdSimplex ℝ (Fin 4) ≃ₜ Convexity.StdSimplex ℝ (Fin 4) where
  toFun z := z.map (faceTwoState f b).2
  invFun z := z.map (faceTwoState f b).2.symm
  left_inv z := by
    simp only [Convexity.StdSimplex.map_map, Equiv.symm_apply_apply]
    exact Convexity.StdSimplex.map_id z
  right_inv z := by
    simp only [Convexity.StdSimplex.map_map, Equiv.apply_symm_apply]
    exact Convexity.StdSimplex.map_id z
  continuous_toFun := Convexity.StdSimplex.continuous_map ℝ _
  continuous_invFun := Convexity.StdSimplex.continuous_map ℝ _

/-- The two actual original face-tube pieces before taking the same original quotient. -/
abbrev FaceTubePieces (δ : ℝ) := Σ _b : Bool, faceBaseTube δ

/-- Native inclusion of the two actual face states into the same original two-simplex carrier. -/
def faceTubePiecesOriginal (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) : OriginalPieces :=
  faceStatePoint (faceTwoState f x.1) x.2.val

/-- The native original face-tube inclusion is continuous. -/
theorem continuous_faceTubePiecesOriginal (f : Fin 4) (δ : ℝ) : Continuous (faceTubePiecesOriginal f
    δ) :=
  continuous_sigma fun b => (continuous_faceStatePoint (faceTwoState f b)).comp
    continuous_subtypeVal

/-- Each actual original face tube has the original native tetrahedron-slice image. -/
theorem faceTube_slice_image (f : Fin 4) (b : Bool) (δ : ℝ) (K : Set (faceBaseTube δ)) :
    (fun z : faceBaseTube δ => faceStatePoint (faceTwoState f b) z.val) '' K =
      {b} ×ˢ ((fun z : faceBaseTube δ => faceTwoStateSimplexHomeomorph f b z.val) '' K) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Set.mem_singleton _, ⟨z, hz, rfl⟩⟩
  · rintro ⟨hb, z, hz, he⟩
    have hb' : y.1 = b := hb
    exact ⟨z, hz, Prod.ext hb'.symm he⟩

/-- Both actual face-tube slices are open maps into their original tetrahedra. -/
theorem isOpenMap_faceTubeSlice (f : Fin 4) (b : Bool) (δ : ℝ) :
    IsOpenMap (fun z : faceBaseTube δ => faceStatePoint (faceTwoState f b) z.val) := by
  intro K hK
  rw [faceTube_slice_image]
  have hs : IsOpenMap (fun z : faceBaseTube δ => faceTwoStateSimplexHomeomorph f b z.val) :=
    (faceTwoStateSimplexHomeomorph f b).isOpenMap.comp (isOpen_faceBaseTube δ).isOpenMap_subtypeVal
  exact (isOpen_discrete _).prod (hs _ hK)

/-- The actual native two-piece face-tube inclusion is an open map. -/
theorem isOpenMap_faceTubePiecesOriginal (f : Fin 4) (δ : ℝ) : IsOpenMap (faceTubePiecesOriginal f
    δ) :=
  isOpenMap_sigma.mpr fun b => isOpenMap_faceTubeSlice f b δ

/-- The actual two face states add no point identifications before the original quotient. -/
theorem faceTubePiecesOriginal_injective (f : Fin 4) (δ : ℝ) : Function.Injective
    (faceTubePiecesOriginal f δ) := by
  rintro ⟨b, z⟩ ⟨d, w⟩ h
  have hb := congrArg (fun y : OriginalPieces => y.1) h
  change b = d at hb
  subst d
  have hp := congrArg (fun y : OriginalPieces => y.2) h
  change faceTwoStateSimplexHomeomorph f b z.val = faceTwoStateSimplexHomeomorph f b w.val at hp
  have hz : z = w := Subtype.ext ((faceTwoStateSimplexHomeomorph f b).injective hp)
  subst w
  rfl

/-- The two actual face-tube pieces embed openly in the same original native carrier. -/
theorem isOpenEmbedding_faceTubePiecesOriginal (f : Fin 4) (δ : ℝ) :
    IsOpenEmbedding (faceTubePiecesOriginal f δ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_faceTubePiecesOriginal f δ)
    (faceTubePiecesOriginal_injective f δ) (isOpenMap_faceTubePiecesOriginal f δ)

/-- Every original face path from an actual tube representative stays in the same actual two-piece
tube image. -/
theorem originalEqvGen_faceTube_range (f : Fin 4) (δ : ℝ)
    {a b : OriginalPieces} (h : Relation.EqvGen OriginalFaceIdentification a b) :
    a ∈ Set.range (faceTubePiecesOriginal f δ) ↔ b ∈ Set.range (faceTubePiecesOriginal f δ) := by
  have hs {a b : OriginalPieces} (h : Relation.EqvGen OriginalFaceIdentification a b)
      (ha : a ∈ Set.range (faceTubePiecesOriginal f δ)) : b ∈ Set.range (faceTubePiecesOriginal f δ)
        := by
    obtain ⟨⟨d, z⟩, rfl⟩ := ha
    obtain ⟨e, he⟩ := originalEqvGen_faceTwoStates f z.val (faceBaseTube_zeroVertices δ z) d b h
    exact ⟨⟨e, z⟩, he⟩
  exact ⟨hs h, hs h.symm⟩

end TauCeti.FigureEight
