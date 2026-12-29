/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Collar
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Deleted

/-!
# Native barycentric radial coordinates

The maximum native vertex weight identifies the disjoint open vertex cones.
The strict common cutoff and deleted-vertex carriers retain the same inherited
faces, for the radial comparison of the actual quotients.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The maximum of the four original native vertex weights. -/
def maxWeight (x : Convexity.StdSimplex ℝ (Fin 4)) : ℝ :=
  max (max (x.weights 0) (x.weights 1)) (max (x.weights 2) (x.weights 3))

/-- Every native vertex weight is bounded by the original radial maximum. -/
theorem weight_le_maxWeight (x : Convexity.StdSimplex ℝ (Fin 4)) (i : Fin 4) :
    x.weights i ≤ maxWeight x := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The maximum is attained at an actual original native vertex. -/
theorem maxWeight_eq_weight (x : Convexity.StdSimplex ℝ (Fin 4)) :
    ∃ i, maxWeight x = x.weights i := by
  have h01 : ∃ i : Fin 4, max (x.weights 0) (x.weights 1) = x.weights i := by
    rcases le_total (x.weights 0) (x.weights 1) with h | h
    · exact ⟨1, max_eq_right h⟩
    · exact ⟨0, max_eq_left h⟩
  have h23 : ∃ i : Fin 4, max (x.weights 2) (x.weights 3) = x.weights i := by
    rcases le_total (x.weights 2) (x.weights 3) with h | h
    · exact ⟨3, max_eq_right h⟩
    · exact ⟨2, max_eq_left h⟩
  rcases le_total (max (x.weights 0) (x.weights 1)) (max (x.weights 2) (x.weights 3)) with h | h
  · obtain ⟨i, hi⟩ := h23
    exact ⟨i, (max_eq_right h).trans hi⟩
  · obtain ⟨i, hi⟩ := h01
    exact ⟨i, (max_eq_left h).trans hi⟩

/-- A bound on all original weights is a bound on the native radial maximum. -/
theorem maxWeight_le (x : Convexity.StdSimplex ℝ (Fin 4)) (r : ℝ)
    (hx : ∀ i, x.weights i ≤ r) : maxWeight x ≤ r := by
  exact max_le (max_le (hx 0) (hx 1)) (max_le (hx 2) (hx 3))

/-- Strict bounds on all original weights give a strict radial bound. -/
theorem maxWeight_lt (x : Convexity.StdSimplex ℝ (Fin 4)) (r : ℝ)
    (hx : ∀ i, x.weights i < r) : maxWeight x < r := by
  exact max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hx 0, hx 1⟩, max_lt_iff.mpr ⟨hx 2, hx 3⟩⟩

/-- The radial maximum is nonnegative on the native simplex. -/
theorem maxWeight_nonneg (x : Convexity.StdSimplex ℝ (Fin 4)) : 0 ≤ maxWeight x :=
  (x.weights_nonneg 0).trans (weight_le_maxWeight x 0)

/-- The original radial maximum is continuous in the native simplex topology. -/
theorem continuous_maxWeight : Continuous maxWeight :=
  ((Convexity.StdSimplex.continuous_weights_apply ℝ 0).max
    (Convexity.StdSimplex.continuous_weights_apply ℝ 1)).max
      ((Convexity.StdSimplex.continuous_weights_apply ℝ 2).max
        (Convexity.StdSimplex.continuous_weights_apply ℝ 3))

/-- The radial maximum is unchanged by the prescribed original affine face permutation. -/
theorem maxWeight_simplexFaceMap (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4)) :
    maxWeight (simplexFaceMap f x) = maxWeight x := by
  apply le_antisymm
  · apply maxWeight_le
    intro i
    obtain ⟨j, rfl⟩ := (facePerm f).surjective i
    rw [simplexFaceMap_weights]
    exact weight_le_maxWeight x j
  · obtain ⟨i, hi⟩ := maxWeight_eq_weight x
    rw [hi, ← simplexFaceMap_weights f x i]
    exact weight_le_maxWeight (simplexFaceMap f x) (facePerm f i)

/-- Two distinct original weights have total at most one in the native simplex. -/
theorem weights_pair_le_one (x : Convexity.StdSimplex ℝ (Fin 4)) (i j : Fin 4) (hij : i ≠ j) :
    x.weights i + x.weights j ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset (Fin 4))) (fun k _ _ => x.weights_nonneg k)
  simpa only [Finset.sum_pair hij, Convexity.StdSimplex.total_of_fintype] using h

/-- Outside a dominant original vertex, every weight is at most its complementary mass. -/
theorem weight_le_complement (x : Convexity.StdSimplex ℝ (Fin 4)) (i j : Fin 4)
    (hij : i ≠ j) : x.weights j ≤ 1 - x.weights i := by
  linarith [weights_pair_le_one x i j hij]

/-- At most one original weight exceeds the disjoint vertex-cone threshold. -/
theorem other_weight_lt_half (x : Convexity.StdSimplex ℝ (Fin 4)) (i j : Fin 4)
    (hij : i ≠ j) (hi : 1 / 2 < x.weights i) : x.weights j < 1 / 2 := by
  linarith [weight_le_complement x i j hij]

/-- The total excess above the cone threshold is exactly the excess of the radial maximum. -/
theorem sum_weight_excess (x : Convexity.StdSimplex ℝ (Fin 4)) :
    (∑ i, max (0 : ℝ) (x.weights i - 1 / 2)) = max 0 (maxWeight x - 1 / 2) := by
  by_cases hx : maxWeight x ≤ 1 / 2
  · have h (i : Fin 4) : max (0 : ℝ) (x.weights i - 1 / 2) = 0 := by
      apply max_eq_left
      linarith [weight_le_maxWeight x i]
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const_zero, max_eq_left (by linarith)]
  · obtain ⟨i, hi⟩ := maxWeight_eq_weight x
    have hip : 1 / 2 < x.weights i := by linarith
    rw [hi]
    apply Finset.sum_eq_single i
    · intro j _ hji
      apply max_eq_left
      linarith [other_weight_lt_half x i j (Ne.symm hji) hip]
    · simp

/-- The same native compact-core pieces with their actual truncation faces omitted. -/
def openCoreTetrahedron : Set (Convexity.StdSimplex ℝ (Fin 4)) := {x | ∀ i, x.weights i < 3 / 4}

/-- The strict original cutoff is open in the native simplex. -/
theorem isOpen_openCoreTetrahedron : IsOpen openCoreTetrahedron := by
  have h : openCoreTetrahedron = ⋂ i : Fin 4, {x | x.weights i < (3 : ℝ) / 4} := by
    ext x
    simp [openCoreTetrahedron]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (Convexity.StdSimplex.continuous_weights_apply ℝ i) continuous_const

/-- Every strict-core point has radial maximum below the common cutoff. -/
theorem maxWeight_openCore_lt (x : openCoreTetrahedron) : maxWeight x.val < 3 / 4 :=
  maxWeight_lt x.val _ x.property

/-- Every deleted-vertex point has radial maximum below the deleted original vertex. -/
theorem maxWeight_deleted_lt (x : deletedTetrahedron) : maxWeight x.val < 1 :=
  maxWeight_lt x.val _ x.property

/-- Each prescribed original affine face map preserves the strict native cutoff. -/
theorem simplexFaceMap_mem_openCore (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : x ∈ openCoreTetrahedron) : simplexFaceMap f x ∈ openCoreTetrahedron := by
  intro i
  obtain ⟨j, rfl⟩ := (facePerm f).surjective i
  rw [simplexFaceMap_weights]
  exact hx j

end TauCeti.FigureEight
