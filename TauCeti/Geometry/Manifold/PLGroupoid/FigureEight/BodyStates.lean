/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Original

/-!
# Actual original simplex-interior strata

Strictly positive native weights exclude every original face generator. The
same original quotient therefore adds no identifications to a simplex-interior
point, even along an arbitrary original face-equivalence path.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual interior of one native original standard tetrahedron. -/
def positiveTetrahedron : Set (Convexity.StdSimplex ℝ (Fin 4)) := {x | ∀ i, 0 < x.weights i}

/-- Strict positivity of all native vertex weights is an open simplex condition. -/
theorem isOpen_positiveTetrahedron : IsOpen positiveTetrahedron := by
  have he : positiveTetrahedron = ⋂ i : Fin 4, {x | 0 < x.weights i} := by
    ext x; simp [positiveTetrahedron]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Convexity.StdSimplex.continuous_weights_apply ℝ i)

/-- Every prescribed original face gluing preserves the actual positive-weight interior predicate. -/
theorem originalFaceIdentification_positive {x y : OriginalPieces}
    (h : OriginalFaceIdentification x y) : x.2 ∈ positiveTetrahedron ↔ y.2 ∈ positiveTetrahedron := by
  cases h with
  | glue f x y onFace coordinates =>
    constructor
    · intro hx
      have h0 := hx f
      rw [onFace] at h0
      exact False.elim (lt_irrefl _ h0)
    · intro hy
      have h0 := hy (facePerm f f)
      rw [coordinates, onFace] at h0
      exact False.elim (lt_irrefl _ h0)

/-- All original equivalence paths preserve the actual simplex-interior predicate. -/
theorem originalEqvGen_positive {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    x.2 ∈ positiveTetrahedron ↔ y.2 ∈ positiveTetrahedron := by
  induction h with
  | rel x y h => exact originalFaceIdentification_positive h
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- No full original face-equivalence path can change an actual positive-weight simplex point. -/
theorem originalEqvGen_positive_eq {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) : x.2 ∈ positiveTetrahedron → x = y := by
  induction h with
  | rel x y h =>
    intro hx
    cases h with
    | glue f x y onFace coordinates =>
      have h0 := hx f
      rw [onFace] at h0
      exact False.elim (lt_irrefl _ h0)
  | refl => intro _; rfl
  | symm x y h ih => intro hy; exact (ih ((originalEqvGen_positive h).mpr hy)).symm
  | trans x y z hxy hyz ihxy ihyz =>
    intro hx
    exact (ihxy hx).trans (ihyz ((originalEqvGen_positive hxy).mp hx))

/-- One actual open original simplex-interior stratum, retaining its tetrahedron tag. -/
def originalBodyPieces (b : Bool) : Set OriginalPieces := {b} ×ˢ positiveTetrahedron

/-- The actual native simplex-interior stratum is open in the original two-piece carrier. -/
theorem isOpen_originalBodyPieces (b : Bool) : IsOpen (originalBodyPieces b) :=
  (isOpen_discrete _).prod isOpen_positiveTetrahedron

end TauCeti.FigureEight
