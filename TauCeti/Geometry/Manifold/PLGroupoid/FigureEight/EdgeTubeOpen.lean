/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeCoordinates

/-!
# Open embedded native edge tubes before the original quotient

The six actual affine tube images are disjoint in the original two-simplex
carrier, because their high-weight vertex pairs are distinct physical edges.
All original equivalence paths from these tubes stay in their actual image.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual six ordered native tube pieces before taking original face identifications. -/
abbrev EdgeTubePieces (δ l r : ℝ) := Σ _n : Fin 6, edgeBaseTube δ l r

/-- Actual affine inclusion of the six native tubes in the same original two-simplex carrier. -/
def edgeTubePiecesOriginal (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) : OriginalPieces :=
  faceStatePoint (edgeCycleState c x.1) x.2.val

/-- Native tube inclusion is continuous in the same original two-simplex topology. -/
theorem continuous_edgeTubePiecesOriginal (c : Fin 2) (δ l r : ℝ) :
    Continuous (edgeTubePiecesOriginal c δ l r) :=
  continuous_sigma fun n => (continuous_faceStatePoint (edgeCycleState c n)).comp
    continuous_subtypeVal

/-- The image of a fixed native tube subset is its actual open tetrahedron slice. -/
theorem edgeTube_slice_image (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (K : Set (edgeBaseTube δ l r)) :
    (fun z : edgeBaseTube δ l r => faceStatePoint (edgeCycleState c n) z.val) '' K =
      {(edgeCycleState c n).1} ×ˢ
        ((fun z : edgeBaseTube δ l r => edgeCycleStateSimplexHomeomorph c n z.val) '' K) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨Set.mem_singleton _, ⟨z, hz, rfl⟩⟩
  · rintro ⟨hb, z, hz, he⟩
    have hb' : y.1 = (edgeCycleState c n).1 := hb
    exact ⟨z, hz, Prod.ext hb'.symm he⟩

/-- Every actual native tube slice is an open map into its original tetrahedron. -/
theorem isOpenMap_edgeTubeSlice (c : Fin 2) (n : Fin 6) (δ l r : ℝ) :
    IsOpenMap (fun z : edgeBaseTube δ l r => faceStatePoint (edgeCycleState c n) z.val) := by
  intro K hK
  rw [edgeTube_slice_image]
  have hs : IsOpenMap (fun z : edgeBaseTube δ l r => edgeCycleStateSimplexHomeomorph c n z.val) :=
    (edgeCycleStateSimplexHomeomorph c n).isOpenMap.comp (isOpen_edgeBaseTube δ l
      r).isOpenMap_subtypeVal
  exact isOpen_discrete _ |>.prod (hs _ hK)

/-- The actual disjoint-union tube inclusion is an open map into the original carrier. -/
theorem isOpenMap_edgeTubePiecesOriginal (c : Fin 2) (δ l r : ℝ) :
    IsOpenMap (edgeTubePiecesOriginal c δ l r) :=
  isOpenMap_sigma.mpr fun n => isOpenMap_edgeTubeSlice c n δ l r

/-- The native tube inclusion introduces no point identifications before the original quotient. -/
theorem edgeTubePiecesOriginal_injective (c : Fin 2) (δ l r : ℝ) :
    Function.Injective (edgeTubePiecesOriginal c δ l r) := by
  rintro ⟨n, z⟩ ⟨m, w⟩ h
  have hb := congrArg (fun x : OriginalPieces => x.1) h
  have hp := congrArg (fun x : OriginalPieces => x.2) h
  change (faceStatePoint (edgeCycleState c n) z.val).2 =
    (faceStatePoint (edgeCycleState c m) w.val).2 at hp
  have hn : n = m := by
    apply edgeCycleSector_edge_injective c
    change sectorEdge (edgeCycleSector c n) = sectorEdge (edgeCycleSector c m)
    rw [← edgeCycleState_physicalEdge, ← edgeCycleState_physicalEdge]
    apply Prod.ext
    · exact hb
    · apply Finset.ext
      intro i
      rw [← edgeCycleState_highVertices c n δ l r z i,
        ← edgeCycleState_highVertices c m δ l r w i, hp]
  subst m
  have hz : z.val = w.val := (edgeCycleStateSimplexHomeomorph c n).injective hp
  have hz' : z = w := Subtype.ext hz
  subst w
  rfl

/-- The actual six native edge tubes form an open embedded subspace of the original carrier. -/
theorem isOpenEmbedding_edgeTubePiecesOriginal (c : Fin 2) (δ l r : ℝ) :
    IsOpenEmbedding (edgeTubePiecesOriginal c δ l r) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_edgeTubePiecesOriginal c δ l r)
    (edgeTubePiecesOriginal_injective c δ l r) (isOpenMap_edgeTubePiecesOriginal c δ l r)

/-- The actual native tube image is saturated under every original face-equivalence path. -/
theorem originalEqvGen_edgeTube_range (c : Fin 2) (δ l r : ℝ)
    {x y : OriginalPieces} (h : Relation.EqvGen OriginalFaceIdentification x y) :
    x ∈ Set.range (edgeTubePiecesOriginal c δ l r) ↔
      y ∈ Set.range (edgeTubePiecesOriginal c δ l r) := by
  have forward {a b : OriginalPieces} (hab : Relation.EqvGen OriginalFaceIdentification a b)
      (ha : a ∈ Set.range (edgeTubePiecesOriginal c δ l r)) :
      b ∈ Set.range (edgeTubePiecesOriginal c δ l r) := by
    obtain ⟨⟨n, z⟩, rfl⟩ := ha
    obtain ⟨m, hm⟩ := originalEqvGen_edgeStates c z.val (edgeBaseTube_zeroVertices δ l r z) n b hab
    exact ⟨⟨m, z⟩, hm⟩
  exact ⟨forward h, forward h.symm⟩

end TauCeti.FigureEight
