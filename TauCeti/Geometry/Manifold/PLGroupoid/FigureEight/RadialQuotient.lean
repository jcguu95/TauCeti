/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialInverse
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Radial comparison of the actual prescribed face quotients

The same original affine face relation is used on the strict compact-core and
deleted-vertex pieces. The native radial homeomorphism carries it in both directions.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The two original tetrahedra with their strict common truncation cutoff. -/
abbrev CoreOpenPieces := Bool × openCoreTetrahedron

/-- Inclusion of the strict-core pieces in the same native untruncated tetrahedra. -/
def coreOpenPiecesOriginal (x : CoreOpenPieces) : OriginalPieces := (x.1, x.2.val)

/-- The original prescribed affine face relation restricted to the strict-core pieces. -/
def CoreOpenFaceIdentification (x y : CoreOpenPieces) : Prop :=
  OriginalFaceIdentification (coreOpenPiecesOriginal x) (coreOpenPiecesOriginal y)

/-- The actual strict-core tetrahedra modulo the same original prescribed affine faces. -/
abbrev CoreOpenQuotient := Quotient (Relation.EqvGen.setoid CoreOpenFaceIdentification)

/-- The native radial homeomorphism retains the two original tetrahedron tags. -/
def radialPiecesHomeomorph : CoreOpenPieces ≃ₜ DeletedPieces :=
  (Homeomorph.refl Bool).prodCongr radialTetrahedronHomeomorph

/-- Radial expansion preserves and reflects every prescribed original zero-face gluing. -/
theorem radial_face_coordinates_iff (f : Fin 4) (x y : openCoreTetrahedron) :
    (x.val.weights f = 0 ∧ ∀ i, y.val.weights (facePerm f i) = x.val.weights i) ↔
    ((radialExpand x).val.weights f = 0 ∧
      ∀ i, (radialExpand y).val.weights (facePerm f i) = (radialExpand x).val.weights i) := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨(radialExpand_weights_eq_zero_iff x f).mpr hf, ?_⟩
    have hy : y = openCoreFaceMap f x := by
      apply Subtype.ext
      apply Convexity.StdSimplex.ext
      ext i
      obtain ⟨j, rfl⟩ := (facePerm f).surjective i
      exact (hc j).trans (simplexFaceMap_weights f x.val j).symm
    intro i
    rw [hy]
    change (radialExpandSimplex (openCoreFaceMap f x)).weights (facePerm f i) =
      (radialExpandSimplex x).weights i
    rw [radialExpandSimplex_faceMap, simplexFaceMap_weights]
  · rintro ⟨hf, hc⟩
    refine ⟨(radialExpand_weights_eq_zero_iff x f).mp hf, ?_⟩
    have he : radialExpand y = radialExpand (openCoreFaceMap f x) := by
      apply Subtype.ext
      change radialExpandSimplex y = radialExpandSimplex (openCoreFaceMap f x)
      rw [radialExpandSimplex_faceMap]
      apply Convexity.StdSimplex.ext
      ext i
      obtain ⟨j, rfl⟩ := (facePerm f).surjective i
      exact (hc j).trans (simplexFaceMap_weights f (radialExpandSimplex x) j).symm
    have hy := radialTetrahedronHomeomorph.injective he
    intro i
    rw [hy]
    exact simplexFaceMap_weights f x.val i

/-- The actual radial piece homeomorphism carries precisely the original generating face relation. -/
theorem radialPiecesHomeomorph_face_iff (x y : CoreOpenPieces) :
    CoreOpenFaceIdentification x y ↔
      DeletedFaceIdentification (radialPiecesHomeomorph x) (radialPiecesHomeomorph y) := by
  rcases x with ⟨b, x⟩
  rcases y with ⟨c, y⟩
  cases b <;> cases c
  · constructor <;> intro h <;> cases h
  · constructor
    · intro h
      cases h with
      | glue f _ _ hf hc =>
        obtain ⟨hf', hc'⟩ := (radial_face_coordinates_iff f x y).mp ⟨hf, hc⟩
        exact OriginalFaceIdentification.glue f (radialExpand x).val (radialExpand y).val hf' hc'
    · intro h
      cases h with
      | glue f _ _ hf hc =>
        obtain ⟨hf', hc'⟩ := (radial_face_coordinates_iff f x y).mpr ⟨hf, hc⟩
        exact OriginalFaceIdentification.glue f x.val y.val hf' hc'
  · constructor <;> intro h <;> cases h
  · constructor <;> intro h <;> cases h

/-- The full original equivalence closure is transported by the native radial homeomorphism. -/
theorem radialPiecesHomeomorph_eqvGen_iff (x y : CoreOpenPieces) :
    Relation.EqvGen CoreOpenFaceIdentification x y ↔
      Relation.EqvGen DeletedFaceIdentification (radialPiecesHomeomorph x)
        (radialPiecesHomeomorph y) := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      exact Relation.EqvGen.rel _ _ ((radialPiecesHomeomorph_face_iff x y).mp h)
    | refl => exact Relation.EqvGen.refl _
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz
  · intro h
    have hl : ∀ (a b : DeletedPieces), Relation.EqvGen DeletedFaceIdentification a b →
        Relation.EqvGen CoreOpenFaceIdentification (radialPiecesHomeomorph.symm a)
          (radialPiecesHomeomorph.symm b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        apply Relation.EqvGen.rel
        apply (radialPiecesHomeomorph_face_iff _ _).mpr
        simpa only [Homeomorph.apply_symm_apply] using hab
      | refl => exact Relation.EqvGen.refl _
      | symm a b h ih => exact ih.symm
      | trans a b c hab hbc ihab ihbc => exact Relation.EqvGen.trans _ _ _ ihab ihbc
    simpa only [Homeomorph.symm_apply_apply] using hl _ _ h

/-- The same original native tetrahedra with strict cutoff and with vertices deleted
have homeomorphic prescribed-face quotients. -/
def radialQuotientHomeomorph : CoreOpenQuotient ≃ₜ DeletedQuotient :=
  Homeomorph.Quotient.congr radialPiecesHomeomorph radialPiecesHomeomorph_eqvGen_iff

end TauCeti.FigureEight
