/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Link
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Strata

/-!
# The actual truncation boundary inside the compact core

Inclusion of the eight-triangle quotient introduces no further identifications.
The defining cutoff is saturated under the original prescribed face equivalence.
Identification with the manifold-model boundary awaits the compact-core atlas.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- An actual native simplex point belongs to at most one truncation face. -/
theorem truncationVertex_unique (x : Convexity.StdSimplex ℝ (Fin 4)) (i j : Fin 4)
    (hi : x.weights i = 3 / 4) (hj : x.weights j = 3 / 4) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (truncationFace_disjoint i j hij) hi hj

/-- The points on an actual truncation face before taking the compact-core quotient. -/
def onTruncation (x : Pieces) : Prop := ∃ i, x.2.val.weights i = 3 / 4

/-- Each prescribed affine face gluing preserves the presence of a truncation face. -/
theorem faceIdentification_onTruncation {x y : Pieces} (h : FaceIdentification x y) :
    onTruncation x ↔ onTruncation y := by
  cases h with
  | glue f x y onFace coordinates =>
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨facePerm f i, (coordinates i).trans hi⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := (facePerm f).surjective j
      exact ⟨i, (coordinates i).symm.trans hj⟩

/-- The actual truncation locus is saturated for the full compact-core face equivalence. -/
theorem eqvGen_onTruncation {x y : Pieces} (h : Relation.EqvGen FaceIdentification x y) :
    onTruncation x ↔ onTruncation y := by
  induction h with
  | rel x y h => exact faceIdentification_onTruncation h
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- A core representative on a cutoff face, retaining its original native vertex label. -/
def boundaryRepresentative (x : Pieces) (i : Fin 4) (hi : x.2.val.weights i = 3 / 4) :
    BoundaryPieces := (x.1, ⟨i, ⟨x.2.val, hi⟩⟩)

/-- Every original core equivalence path between cutoff points is a genuine boundary-side path. -/
theorem eqvGen_restrict_boundary {x y : Pieces} (h : Relation.EqvGen FaceIdentification x y) :
    ∀ (i j : Fin 4) (hi : x.2.val.weights i = 3 / 4) (hj : y.2.val.weights j = 3 / 4),
      Relation.EqvGen BoundaryFaceIdentification (boundaryRepresentative x i hi)
        (boundaryRepresentative y j hj) := by
  induction h with
  | rel x y h =>
    cases h with
    | glue f x y onFace coordinates =>
      intro i j hi hj
      have hp := (coordinates i).trans hi
      have hjp := truncationVertex_unique y.val j (facePerm f i) hj hp
      subst j
      exact Relation.EqvGen.rel _ _
        (BoundaryFaceIdentification.glue f i ⟨x.val, hi⟩ ⟨y.val, hp⟩ onFace coordinates)
  | refl x =>
    intro i j hi hj
    have hij := truncationVertex_unique x.2.val i j hi hj
    subst j
    exact Relation.EqvGen.refl _
  | symm x y h ih =>
    intro i j hi hj
    exact (ih j i hj hi).symm
  | trans x y z hxy hyz ihxy ihyz =>
    intro i k hi hk
    obtain ⟨j, hj⟩ := (eqvGen_onTruncation hxy).mp ⟨i, hi⟩
    exact Relation.EqvGen.trans _ _ _ (ihxy i j hi hj) (ihyz j k hj hk)

/-- Inclusion of the actual eight-triangle quotient introduces no extra identifications. -/
theorem boundaryLinkInclusion_injective : Function.Injective boundaryLinkInclusion := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (eqvGen_restrict_boundary (Quotient.exact h)
        x.2.1 y.2.1 x.2.2.property y.2.2.property)

/-- The cutoff locus in the actual compact quotient, before its manifold-model identification. -/
def TruncationLocus : Set CompactCore :=
  {q | ∃ x : Pieces, Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = q ∧
    onTruncation x}

/-- The actual image of the eight-triangle quotient is precisely the original cutoff locus. -/
theorem range_boundaryLinkInclusion : Set.range boundaryLinkInclusion = TruncationLocus := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      exact ⟨boundaryPiecesInclusion x, rfl, x.2.1, x.2.2.property⟩
  · rintro ⟨x, hx, i, hi⟩
    exact ⟨Quotient.mk _ (boundaryRepresentative x i hi), hx⟩

/-- Cutoff-locus membership is detected on every representative of the actual compact quotient. -/
theorem quotient_mk_mem_TruncationLocus_iff (x : Pieces) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ TruncationLocus ↔
      onTruncation x := by
  constructor
  · rintro ⟨y, hy, hi⟩
    exact (eqvGen_onTruncation (Quotient.exact hy)).mp hi
  · intro hi
    exact ⟨x, rfl, hi⟩

end TauCeti.FigureEight
