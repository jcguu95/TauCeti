/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.SimpleBoundaryGroupoid

/-!
# Actual native six-sector edge representatives

The six original edge states give genuine truncated compact pieces in the
actual six-sector edge chart. Its native model value is precisely the original
edge-seam coordinates followed by the common affine model. Every
original representative in the actual face source belongs to these same two
native tubes, preserving all original face maps and weights.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The original six-state native edge tube gives an actual compact truncated piece. -/
def edgeCorePiece (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2) (x : EdgeTubePieces δ
    l r) : Pieces :=
  ((edgeTubePiecesOriginal c δ l r x).1, ⟨(edgeTubePiecesOriginal c δ l r x).2, by
    simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq]
    exact fun i => (edgeCycleState_mem_openCore c x.1 δ l r hl hr x.2 i).le⟩)

/-- The same original native edge representative belongs to the actual compact-core chart source. -/
def coreEdgeRepresentative (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2) (x :
    EdgeTubePieces δ l r) : CoreEdgeTube c δ l r :=
  ⟨Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (edgeCorePiece c δ l r hl hr x), ⟨x,
    rfl⟩⟩

/-- The original sector coordinate homeomorphism retains precisely the six original native tube
coordinates. -/
theorem originalEdgeTubePlaneHomeomorph_mk (c : Fin 2) (δ l r : ℝ) (x : EdgeTubePieces δ l r) :
    (originalEdgeTubePlaneHomeomorph c δ l r (edgeTubePieceProjection c δ l r x)).val =
      edgeTubeCoordinates c δ l r x := by
  change (edgeTubeQuotientHomeomorph c δ l r ((originalEdgeTubeHomeomorph c δ l r).symm
    ((originalEdgeTubeHomeomorph c δ l r) (Quotient.mk (edgeTubeSetoid c δ l r) x)))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The actual core-to-original edge comparison retains exactly the same native tube representative.
-/
theorem coreEdgeTubeHomeomorph_mk (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2) (x :
    EdgeTubePieces δ l r) :
    coreEdgeTubeHomeomorph c δ l r hl hr (coreEdgeRepresentative c δ l r hl hr x) =
      edgeTubePieceProjection c δ l r x := by
  apply Subtype.ext
  rfl

/-- Actual edge model coordinates retain the genuine original sector plane chart and common affine
model. -/
theorem coreEdgeModelHomeomorph_mk (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2) (x :
    EdgeTubePieces δ l r) :
    (coreEdgeModelHomeomorph c δ l r hl hr (coreEdgeRepresentative c δ l r hl hr x)).val.val =
      planeModelHomeomorph (edgeTubeCoordinates c δ l r x) := by
  change planeModelHomeomorph (originalEdgeTubePlaneHomeomorph c δ l r
    (coreEdgeTubeHomeomorph c δ l r hl hr (coreEdgeRepresentative c δ l r hl hr x))).val = _
  rw [coreEdgeTubeHomeomorph_mk, originalEdgeTubePlaneHomeomorph_mk]

/-- The actual native edge chart on each genuine original tube representative has its original
sector affine formula. -/
theorem nativeEdgeChart_mk (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2)
    (p : CoreEdgeTube c δ l r) (x : EdgeTubePieces δ l r) :
    (nativeInteriorChart (.edge c δ l r hl hr p) (Quotient.mk (Relation.EqvGen.setoid
      FaceIdentification)
      (edgeCorePiece c δ l r hl hr x))).val = planeModelHomeomorph (edgeTubeCoordinates c δ l r x)
        := by
  have he := nativeInteriorChart_apply (.edge c δ l r hl hr p) (coreEdgeRepresentative c δ l r hl hr
    x)
  change nativeInteriorChart (.edge c δ l r hl hr p) (Quotient.mk _ (edgeCorePiece c δ l r hl hr x))
    =
    (coreEdgeModelHomeomorph c δ l r hl hr (coreEdgeRepresentative c δ l r hl hr x)).val at he
  exact (congrArg Subtype.val he).trans (coreEdgeModelHomeomorph_mk c δ l r hl hr x)

/-- Every original compact representative in the actual native edge source is one of the same six
genuine original tube states. -/
theorem nativeEdgeChart_source_original (c : Fin 2) (δ l r : ℝ) (hl : -(1 / 2) < l) (hr : r < 1 / 2)
    (p : CoreEdgeTube c δ l r) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeInteriorChart (.edge c
      δ l r hl hr p)).source) :
    ∃ z : EdgeTubePieces δ l r, x = edgeCorePiece c δ l r hl hr z := by
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreEdgeTube c δ l r := by
    simpa only [nativeInteriorChart_source, nativeInteriorSource] using hx
  obtain ⟨z, hz⟩ := (originalQuotient_mk_mem_edgeTube_iff c δ l r (x.1, x.2.val)).mp hs
  refine ⟨z, Prod.ext ?_ (Subtype.ext ?_)⟩
  · exact (congrArg Prod.fst hz).symm
  · exact (congrArg Prod.snd hz).symm

end TauCeti.FigureEight
