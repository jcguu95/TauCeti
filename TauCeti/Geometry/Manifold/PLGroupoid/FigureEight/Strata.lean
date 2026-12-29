/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Collar

/-!
# The local strata of the actual truncated tetrahedra

No original tetrahedron vertex remains. At most two inherited faces and one
truncation face can meet at a point, giving the interior, face and edge chart cases.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The common vertex cutoff excludes every original native simplex vertex. -/
theorem truncatedTetrahedron_ne_single (x : truncatedTetrahedron) (i : Fin 4) :
    x.val ≠ Convexity.StdSimplex.single i := by
  intro h
  have hx := x.property
  simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq] at hx
  have hi := hx i
  rw [h] at hi
  norm_num at hi

/-- Every point of either truncated tetrahedron lies on an edge or a higher-dimensional stratum. -/
theorem truncatedTetrahedron_support_two_le (x : truncatedTetrahedron) :
    2 ≤ x.val.weights.support.card := by
  have hpos := Finset.one_le_card.mpr x.val.support_weights_nonempty
  by_contra h
  have he : x.val.weights.support.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
  exact truncatedTetrahedron_ne_single x i
    (Convexity.StdSimplex.support_weights_eq_singleton.mp hi)

/-- The inherited faces through an actual point are exactly its zero-weight vertices. -/
def inheritedFaces (x : truncatedTetrahedron) : Finset (Fin 4) :=
  Finset.univ \ x.val.weights.support

/-- A point of either actual truncated tetrahedron lies on at most two inherited faces. -/
theorem inheritedFaces_card_le_two (x : truncatedTetrahedron) :
    (inheritedFaces x).card ≤ 2 := by
  have h := truncatedTetrahedron_support_two_le x
  rw [inheritedFaces, Finset.card_sdiff, Finset.inter_univ]
  norm_num
  omega

/-- Two different native truncation faces are disjoint before taking the face quotient. -/
theorem truncationFace_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (truncationFace i) (truncationFace j) := by
  apply (vertexCone_disjoint i j hij).mono
  · intro x hx
    change x.weights i = 3 / 4 at hx
    change 1 / 2 < x.weights i ∧ x.weights i < 1
    rw [hx]
    norm_num
  · intro x hx
    change x.weights j = 3 / 4 at hx
    change 1 / 2 < x.weights j ∧ x.weights j < 1
    rw [hx]
    norm_num

end TauCeti.FigureEight
