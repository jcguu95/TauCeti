/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialAlgebra

/-!
# Contraction of the original deleted-vertex tetrahedron

Contraction retains the same native simplex and its original faces, with all
four vertex weights strictly below the common three-quarter cutoff.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The contraction factor times complementary mass in an original vertex cone. -/
theorem radialContractScale_mul_complement (m : ℝ) (hm0 : 1 / 2 < m) (hm1 : m < 1) :
    radialContractScale m * (1 - m) = 3 / 4 - m / 2 := by
  have hd : 1 - m ≠ 0 := by linarith
  simp only [radialContractScale, max_eq_right (by linarith : 0 ≤ m - 1 / 2)]
  field_simp
  ring

/-- Every actual contraction coordinate in a deleted native tetrahedron is nonnegative. -/
theorem radialContractCoord_nonneg (x : deletedTetrahedron) (j : Fin 4) :
    0 ≤ radialContractCoord (maxWeight x.val) (x.val.weights j) := by
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · rw [radialContractCoord_of_le_half _ _ hx (weight_le_maxWeight x.val j)]
    exact x.val.weights_nonneg j
  · obtain ⟨i, hi⟩ := maxWeight_eq_weight x.val
    have hm : 1 / 2 < maxWeight x.val := lt_of_not_ge hx
    have hip : 1 / 2 < x.val.weights i := by linarith
    by_cases hji : j = i
    · subst j
      rw [← hi, radialContractCoord_self _ hm (maxWeight_deleted_lt x)]
      linarith
    · rw [radialContractCoord_other _ _ (other_weight_lt_half x.val i j (Ne.symm hji) hip).le]
      exact mul_nonneg (by linarith [one_le_radialContractScale _ (maxWeight_deleted_lt x)])
        (x.val.weights_nonneg j)

/-- The actual contraction as a native standard simplex point. -/
def radialContractSimplex (x : deletedTetrahedron) : Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i => radialContractCoord (maxWeight x.val) (x.val.weights i))
  nonneg i := by
    change 0 ≤ radialContractCoord (maxWeight x.val) (x.val.weights i)
    exact radialContractCoord_nonneg x i
  total := by
    have hs : (∑ i, radialContractScale (maxWeight x.val) * x.val.weights i) =
        radialContractScale (maxWeight x.val) := by
      rw [← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one]
    have he : (∑ i, max (0 : ℝ) (x.val.weights i - 1 / 2) / (2 * (1 - maxWeight x.val))) =
        max 0 (maxWeight x.val - 1 / 2) / (2 * (1 - maxWeight x.val)) := by
      simpa only [div_eq_mul_inv, Finset.sum_mul] using
        congrArg (fun r : ℝ => r / (2 * (1 - maxWeight x.val))) (sum_weight_excess x.val)
    have ht : (∑ i, radialContractCoord (maxWeight x.val) (x.val.weights i)) = 1 := by
      simp only [radialContractCoord, Finset.sum_sub_distrib]
      rw [hs, he]
      dsimp [radialContractScale]
      ring
    simpa [Finsupp.sum_fintype] using ht

/-- The actual contraction retains the specified original barycentric formula. -/
@[simp] theorem radialContractSimplex_weights (x : deletedTetrahedron) (i : Fin 4) :
    (radialContractSimplex x).weights i = radialContractCoord (maxWeight x.val) (x.val.weights i) :=
      by
  simp [radialContractSimplex]

/-- Outside the original vertex cones the native contraction is the identity. -/
theorem radialContractSimplex_of_le_half (x : deletedTetrahedron) (hx : maxWeight x.val ≤ 1 / 2) :
    radialContractSimplex x = x.val := by
  apply Convexity.StdSimplex.ext
  ext i
  rw [radialContractSimplex_weights]
  exact radialContractCoord_of_le_half _ _ hx (weight_le_maxWeight x.val i)

/-- The dominant original native vertex contracts by the inverse affine radial formula. -/
theorem radialContractSimplex_dominant (x : deletedTetrahedron) (i : Fin 4)
    (hi : maxWeight x.val = x.val.weights i) (hx : 1 / 2 < maxWeight x.val) :
    (radialContractSimplex x).weights i = maxWeight x.val / 2 + 1 / 4 := by
  rw [radialContractSimplex_weights, ← hi]
  exact radialContractCoord_self _ hx (maxWeight_deleted_lt x)

/-- Every transverse contraction weight stays below the original vertex-cone threshold. -/
theorem radialContractSimplex_other_le_half (x : deletedTetrahedron) (i j : Fin 4)
    (hi : maxWeight x.val = x.val.weights i) (hji : j ≠ i) :
    (radialContractSimplex x).weights j ≤ 1 / 2 := by
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · rw [radialContractSimplex_of_le_half x hx]
    exact (weight_le_maxWeight x.val j).trans hx
  · have hx := lt_of_not_ge hx
    have hip : 1 / 2 < x.val.weights i := by linarith
    have hj := other_weight_lt_half x.val i j (Ne.symm hji) hip
    have hc := weight_le_complement x.val i j (Ne.symm hji)
    rw [← hi] at hc
    have hr0 : 0 ≤ radialContractScale (maxWeight x.val) := by
      linarith [one_le_radialContractScale _ (maxWeight_deleted_lt x)]
    rw [radialContractSimplex_weights, radialContractCoord_other _ _ hj.le]
    have hb := mul_le_mul_of_nonneg_left hc hr0
    rw [radialContractScale_mul_complement _ hx (maxWeight_deleted_lt x)] at hb
    linarith

/-- The radial maximum of the contracted vertex cone is its actual contracted dominant weight. -/
theorem maxWeight_radialContractSimplex_of_half_lt (x : deletedTetrahedron)
    (hx : 1 / 2 < maxWeight x.val) :
    maxWeight (radialContractSimplex x) = maxWeight x.val / 2 + 1 / 4 := by
  obtain ⟨i, hi⟩ := maxWeight_eq_weight x.val
  have he := radialContractSimplex_dominant x i hi hx
  apply le_antisymm
  · apply maxWeight_le
    intro j
    by_cases hji : j = i
    · subst j
      exact he.le
    · linarith [radialContractSimplex_other_le_half x i j hi hji]
  · rw [← he]
    exact weight_le_maxWeight (radialContractSimplex x) i

/-- The actual contraction returns all four weights strictly below the original truncation cutoff.
-/
theorem maxWeight_radialContractSimplex_lt_cutoff (x : deletedTetrahedron) :
    maxWeight (radialContractSimplex x) < 3 / 4 := by
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · rw [radialContractSimplex_of_le_half x hx]
    linarith
  · rw [maxWeight_radialContractSimplex_of_half_lt x (lt_of_not_ge hx)]
    linarith [maxWeight_deleted_lt x]

/-- The contraction maps the same original deleted tetrahedron to the strict compact-core carrier.
-/
def radialContract (x : deletedTetrahedron) : openCoreTetrahedron :=
  ⟨radialContractSimplex x, fun i => (weight_le_maxWeight (radialContractSimplex x) i).trans_lt
    (maxWeight_radialContractSimplex_lt_cutoff x)⟩

/-- The original native contraction is continuous before restricting its target. -/
theorem continuous_radialContractSimplex : Continuous radialContractSimplex := by
  have hm : Continuous (fun x : deletedTetrahedron => maxWeight x.val) :=
    continuous_maxWeight.comp continuous_subtypeVal
  have hc (r : ℝ) : Continuous (fun _ : deletedTetrahedron => r) := continuous_const
  have hd : Continuous (fun x : deletedTetrahedron => 2 * (1 - maxWeight x.val)) :=
    (hc 2).mul ((hc 1).sub hm)
  have hn (x : deletedTetrahedron) : 2 * (1 - maxWeight x.val) ≠ 0 := by
    linarith [maxWeight_deleted_lt x]
  have hr : Continuous (fun x : deletedTetrahedron => radialContractScale (maxWeight x.val)) :=
    (hc 1).add (((hc 0).max (hm.sub (hc (1 / 2)))).div hd hn)
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro i
  have hi : Continuous (fun x : deletedTetrahedron => x.val.weights i) :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtypeVal
  have hcoord : Continuous (fun x : deletedTetrahedron =>
      radialContractCoord (maxWeight x.val) (x.val.weights i)) :=
    (hr.mul hi).sub (((hc 0).max (hi.sub (hc (1 / 2)))).div hd hn)
  convert hcoord using 1
  ext x
  exact radialContractSimplex_weights x i

/-- The contraction is continuous into the strict native compact-core tetrahedron. -/
theorem continuous_radialContract : Continuous radialContract :=
  continuous_radialContractSimplex.subtype_mk _

end TauCeti.FigureEight
