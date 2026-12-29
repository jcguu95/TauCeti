/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryDevelopmentBounds

/-!
# Finite actual native boundary period branches

The original developed triangles and the four actual boundary rectangles bound
both period indices to zero or one. Thus every actual native boundary chart
and every original representative uses one of thirty-two original affine
weight branches: two tetrahedra, four high vertices, and two choices of each
native period.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The two actual integer period branches required by the four original native rectangles. -/
def nativeBoundaryPeriod (b : Bool) : ℤ := if b then 1 else 0

/-- An original developed point in the fixed lattice bounds uses only periods zero or one in each
native rectangle. -/
theorem torusLocalChart_finite_periods (i j : Bool) (u : ℝ × ℝ)
    (hu : 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ -2 ≤ u.2 ∧ u.2 ≤ 3)
    (hs : nativeTorusProjection u ∈ (torusLocalChart (torusHorizontalCut i) (torusVerticalCut
      j)).source) :
    ∃ n m : Bool, torusLocalChart (torusHorizontalCut i) (torusVerticalCut j) (nativeTorusProjection
      u) =
      torusPeriodAffine (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) u := by
  obtain ⟨n, m, hn, hm⟩ := torusLocalChart_period_shift (torusHorizontalCut i) (torusVerticalCut j)
    u hs
  have ht := (torusLocalChart (torusHorizontalCut i) (torusVerticalCut j)).map_source hs
  rw [torusLocalChart_target] at ht
  dsimp only [nativeTorusProjection] at ht
  have hi0 : 0 ≤ torusHorizontalCut i := by cases i <;> norm_num [torusHorizontalCut]
  have hi1 : torusHorizontalCut i ≤ 1 / 2 := by cases i <;> norm_num [torusHorizontalCut]
  have hj0 : 0 ≤ torusVerticalCut j := by cases j <;> norm_num [torusVerticalCut]
  have hj1 : torusVerticalCut j ≤ 2 := by cases j <;> norm_num [torusVerticalCut]
  have hn0 : (-1 : ℝ) < n := by linarith [ht.1.1, hu.2.1]
  have hn2 : (n : ℝ) < 2 := by linarith [ht.1.2, hu.1]
  have hm0 : (-1 : ℝ) < m := by linarith [ht.2.1, hu.2.2.2]
  have hm2 : (m : ℝ) < 2 := by linarith [ht.2.2, hu.2.2.1]
  have hn0' : (-1 : ℤ) < n := by exact_mod_cast hn0
  have hn2' : n < 2 := by exact_mod_cast hn2
  have hm0' : (-1 : ℤ) < m := by exact_mod_cast hm0
  have hm2' : m < 2 := by exact_mod_cast hm2
  have hnn : n = 0 ∨ n = 1 := by omega
  have hmm : m = 0 ∨ m = 1 := by omega
  rcases hnn with rfl | rfl <;> rcases hmm with rfl | rfl
  · exact ⟨false, false, Prod.ext hn hm⟩
  · exact ⟨false, true, Prod.ext hn hm⟩
  · exact ⟨true, false, Prod.ext hn hm⟩
  · exact ⟨true, true, Prod.ext hn hm⟩

/-- Every original representative in one of the four actual native boundary charts has a finite
genuine affine formula and inverse. -/
theorem nativeBoundaryChart_affine_representative (a d : Bool) (x : Pieces)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
      CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d)) :
    ∃ i : Fin 4, ∃ n m : Bool, 1 / 2 < x.2.val.weights i ∧
      (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d) (Quotient.mk _ x)).val =
        boundarySectorAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) x.2.val.weights
          ∧
      boundarySectorWeightsAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
        (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d) (Quotient.mk _ x)).val =
          x.2.val.weights := by
  obtain ⟨i, hi, hs, hc⟩ := coreBoundaryChart_representative_exists (torusHorizontalCut a)
    (torusVerticalCut d) x hq
  obtain ⟨n, m, he⟩ := torusLocalChart_finite_periods a d (boundaryNormalizedPlane x.1 i
    x.2.val.weights)
    (boundaryNormalizedPlane_bounds x.1 i (coreConeSimplex x i hi)) hs.2
  have hA : (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d) (Quotient.mk _ x)).val =
      boundarySectorAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) x.2.val.weights
        :=
    hc.trans (boundarySectorCoordinates_eq_affine x.1 i (torusHorizontalCut a) (torusVerticalCut d)
      (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) x.2.val.weights hs.1.ne he)
  refine ⟨i, n, m, hi, hA, ?_⟩
  rw [hA]
  exact boundarySectorWeightsAffine_left_inv x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
    x.2.val.weights x.2.val.total_of_fintype

end TauCeti.FigureEight
