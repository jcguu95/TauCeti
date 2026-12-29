/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Torus

/-!
# The eight triangles in a rectangular fundamental region

Each of the four unit-height rows has a lower triangle from the first tetrahedron
and an upper triangle from the second. Only four-unit vertical translations are
used to put the original affine developments in this rectangle.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The row of each original boundary triangle in the four-unit fundamental rectangle. -/
def tileRow (b : Bool) (i : Fin 4) : Fin 4 :=
  (if b then ![3, 1, 2, 0] else ![0, 2, 1, 3]) i

/-- The vertical translation putting the original triangle into its fundamental row. -/
def tileShift (b : Bool) (i : Fin 4) : ℤ :=
  (if b then ![4, 0, 4, 0] else ![0, 0, 0, 4]) i

/-- The prescribed affine development translated into the fundamental rectangle. -/
def tileDevelopment (b : Bool) (i : Fin 4) (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![boundaryDevelopment b i x 0, boundaryDevelopment b i x 1 + (tileShift b i : ℝ)]

/-- The lower or upper triangle of a unit square in the four-unit fundamental rectangle. -/
def tileTriangle (b : Bool) (i : Fin 4) : Set (Fin 2 → ℝ) :=
  {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ (tileRow b i : ℝ) ≤ z 1 ∧ z 1 ≤ (tileRow b i : ℝ) + 1 ∧
    if b then 1 ≤ z 0 + z 1 - (tileRow b i : ℝ)
      else z 0 + z 1 - (tileRow b i : ℝ) ≤ 1}

/-- Every original affine triangle lies in its specified triangular half of the fundamental row. -/
theorem tileDevelopment_mem_of_weights (b : Bool) (i : Fin 4) (x : Fin 4 → ℝ)
    (hi : x i = 3 / 4) (hs : ∑ j, x j = 1) (hx : ∀ j, j ≠ i → 0 ≤ x j) :
    tileDevelopment b i x ∈ tileTriangle b i := by
  have hnonneg (j : Fin 4) : 0 ≤ x j := by
    by_cases hj : j = i
    · rw [hj, hi]
      norm_num
    · exact hx j hj
  have h0 := hnonneg 0
  have h1 := hnonneg 1
  have h2 := hnonneg 2
  have h3 := hnonneg 3
  cases b <;> fin_cases i <;>
    norm_num [tileDevelopment, tileTriangle, tileRow, tileShift, boundaryDevelopment,
      boundaryVertex, Fin.sum_univ_four] at * <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The actual native truncation faces develop into the eight fundamental triangles. -/
theorem tileDevelopment_mem (b : Bool) (i : Fin 4) (x : truncationFace i) :
    tileDevelopment b i x.val.weights ∈ tileTriangle b i :=
  tileDevelopment_mem_of_weights b i x.val.weights x.property x.val.total_of_fintype
    (fun j _ => x.val.weights_nonneg j)

end TauCeti.FigureEight
