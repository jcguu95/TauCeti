/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyBoundaryGroupoid

/-!
# Actual native inherited-face representatives

The two original face states give genuine truncated compact pieces in the
actual inherited-face chart. Its native model value is precisely the original
signed face-seam coordinates followed by the common affine model. Every
original representative in the actual face source belongs to these same two
native tubes, preserving all original face maps and weights.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The original two-state native face tube gives an actual compact truncated piece. -/
def faceCorePiece (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) : Pieces :=
  ((faceTubePiecesOriginal f δ x).1, ⟨(faceTubePiecesOriginal f δ x).2, by
    simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq]
    exact fun i => (faceTwoState_mem_openCore f x.1 δ x.2 i).le⟩)

/-- The same original native face representative belongs to the actual compact-core chart source. -/
def coreFaceRepresentative (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) : CoreFaceTube f δ :=
  ⟨Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (faceCorePiece f δ x), ⟨x, rfl⟩⟩

/-- The original signed coordinate homeomorphism retains precisely the two original native tube
coordinates. -/
theorem originalFaceTubePlaneHomeomorph_mk (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    (originalFaceTubePlaneHomeomorph f δ (faceTubePieceProjection f δ x)).val = faceTubeCoordinates
      δ x := by
  change (faceTubeQuotientHomeomorph f δ ((originalFaceTubeHomeomorph f δ).symm
    ((originalFaceTubeHomeomorph f δ) (Quotient.mk (faceTubeSetoid f δ) x)))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The actual core-to-original face comparison retains exactly the same native tube representative.
-/
theorem coreFaceTubeHomeomorph_mk (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    coreFaceTubeHomeomorph f δ (coreFaceRepresentative f δ x) = faceTubePieceProjection f δ x := by
  apply Subtype.ext
  rfl

/-- Actual face model coordinates retain the genuine original signed plane chart and common affine
model. -/
theorem coreFaceModelHomeomorph_mk (f : Fin 4) (δ : ℝ) (x : FaceTubePieces δ) :
    (coreFaceModelHomeomorph f δ (coreFaceRepresentative f δ x)).val.val =
      planeModelHomeomorph (faceTubeCoordinates δ x) := by
  change planeModelHomeomorph (originalFaceTubePlaneHomeomorph f δ
    (coreFaceTubeHomeomorph f δ (coreFaceRepresentative f δ x))).val = _
  rw [coreFaceTubeHomeomorph_mk, originalFaceTubePlaneHomeomorph_mk]

/-- The actual native face chart on each genuine original tube representative has its original
signed affine formula. -/
theorem nativeFaceChart_mk (f : Fin 4) (δ : ℝ)
    (p : CoreFaceTube f δ) (x : FaceTubePieces δ) :
    (nativeInteriorChart (.face f δ p) (Quotient.mk (Relation.EqvGen.setoid FaceIdentification)
      (faceCorePiece f δ x))).val = planeModelHomeomorph (faceTubeCoordinates δ x) := by
  have he := nativeInteriorChart_apply (.face f δ p) (coreFaceRepresentative f δ x)
  change nativeInteriorChart (.face f δ p) (Quotient.mk _ (faceCorePiece f δ x)) =
    (coreFaceModelHomeomorph f δ (coreFaceRepresentative f δ x)).val at he
  exact (congrArg Subtype.val he).trans (coreFaceModelHomeomorph_mk f δ x)

/-- Every original compact representative in the actual native face source is one of the same two
genuine original tube states. -/
theorem nativeFaceChart_source_original (f : Fin 4) (δ : ℝ)
    (p : CoreFaceTube f δ) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeInteriorChart (.face f
      δ p)).source) :
    ∃ z : FaceTubePieces δ, x = faceCorePiece f δ z := by
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreFaceTube f δ := by
    simpa only [nativeInteriorChart_source, nativeInteriorSource] using hx
  obtain ⟨z, hz⟩ := (originalQuotient_mk_mem_faceTube_iff f δ (x.1, x.2.val)).mp hs
  refine ⟨z, Prod.ext ?_ (Subtype.ext ?_)⟩
  · exact (congrArg Prod.fst hz).symm
  · exact (congrArg Prod.snd hz).symm

end TauCeti.FigureEight
