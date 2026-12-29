/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryGroupoid
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeAffine

/-!
# Genuine native body-chart representatives

The actual body chart retains the same original positive truncated simplex.
Its real model coordinates are precisely the original linear sector formula
followed by the common affine model. Every original representative of a point
in the actual body chart has its fixed original tetrahedron tag, positive
weights and strict cutoff.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual original body chart retains its original positive simplex coordinates. -/
theorem originalBodyPlaneHomeomorph_mk (b : Bool) (x : originalBodyPieces b) :
    (originalBodyPlaneHomeomorph b (originalBodyMap b x)).val = edgeSectorCoordinates 0 0 x.val.2 :=
      by
  change (positiveSimplexPlaneHomeomorph 0 0 (originalBodyPiecesSimplexHomeomorph b
    ((originalBodyHomeomorph b).symm ((originalBodyHomeomorph b) x)))).val = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The actual core-body source criterion at every original native compact representative. -/
theorem coreBody_mk_iff (b : Bool) (x : Pieces) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBody b ↔
      x.1 = b ∧ x.2.val ∈ positiveTetrahedron ∧ x.2.val ∈ openCoreTetrahedron := by
  constructor
  · intro hx
    have hb : Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (x.1, x.2.val) ∈
      OriginalBody b := hx.1
    have hs := (originalQuotient_mk_mem_body_iff b (x.1, x.2.val)).mp hb
    exact ⟨hs.1, hs.2, (quotient_mk_not_mem_TruncationLocus_iff x).mp hx.2⟩
  · rintro ⟨hb, hp, ht⟩
    rw [← hb]
    exact coreBody_chart_cover x hp ht

/-- The genuine native core-body point associated to the same original positive strict-cutoff
simplex. -/
def coreBodyRepresentative (b : Bool) (x : truncatedTetrahedron)
    (hp : x.val ∈ positiveTetrahedron) (ht : x.val ∈ openCoreTetrahedron) : CoreBody b :=
  ⟨Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x), coreBody_chart_cover (b, x) hp
    ht⟩

/-- The actual body comparison retains the same original positive simplex representative. -/
theorem coreBodyHomeomorph_mk (b : Bool) (x : truncatedTetrahedron)
    (hp : x.val ∈ positiveTetrahedron) (ht : x.val ∈ openCoreTetrahedron) :
    (coreBodyHomeomorph b (coreBodyRepresentative b x hp ht)).val =
      originalBodyMap b ⟨(b, x.val), ⟨mem_singleton b, hp⟩⟩ := by
  apply Subtype.ext
  rfl

/-- Actual native body model coordinates retain the original linear simplex coordinates and common
affine model. -/
theorem coreBodyModelHomeomorph_mk (b : Bool) (x : truncatedTetrahedron)
    (hp : x.val ∈ positiveTetrahedron) (ht : x.val ∈ openCoreTetrahedron) :
    (coreBodyModelHomeomorph b (coreBodyRepresentative b x hp ht)).val.val =
      planeModelHomeomorph (edgeSectorCoordinates 0 0 x.val) := by
  change planeModelHomeomorph (originalBodyPlaneHomeomorph b
    (coreBodyHomeomorph b (coreBodyRepresentative b x hp ht)).val).val = _
  rw [coreBodyHomeomorph_mk, originalBodyPlaneHomeomorph_mk]

/-- The genuine extended native body chart has the same original affine representative formula. -/
theorem nativeBodyChart_mk (b : Bool) (p : CoreBody b) (x : truncatedTetrahedron)
    (hp : x.val ∈ positiveTetrahedron) (ht : x.val ∈ openCoreTetrahedron) :
    (nativeInteriorChart (.body b p) (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b,
      x))).val =
      planeModelHomeomorph (edgeSectorCoordinates 0 0 x.val) := by
  have he := nativeInteriorChart_apply (.body b p) (coreBodyRepresentative b x hp ht)
  change nativeInteriorChart (.body b p) (Quotient.mk _ (b, x)) =
    (coreBodyModelHomeomorph b (coreBodyRepresentative b x hp ht)).val at he
  exact (congrArg Subtype.val he).trans (coreBodyModelHomeomorph_mk b x hp ht)

end TauCeti.FigureEight
