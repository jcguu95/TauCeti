/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialExpand
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialContract

/-!
# The native radial tetrahedron homeomorphism

Expansion and contraction are inverse on the same original standard simplex.
They identify the strict three-quarter cutoff with deletion of its four vertices.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every transverse expansion coordinate remains below the original vertex-cone threshold. -/
theorem radialExpandSimplex_other_le_half (x : openCoreTetrahedron) (i j : Fin 4)
    (hi : maxWeight x.val = x.val.weights i) (hji : j ≠ i) :
    (radialExpandSimplex x).weights j ≤ 1 / 2 := by
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · rw [radialExpandSimplex_of_le_half x hx]
    exact (weight_le_maxWeight x.val j).trans hx
  · have hx := lt_of_not_ge hx
    have hip : 1 / 2 < x.val.weights i := by linarith [hx]
    have hj := other_weight_lt_half x.val i j (Ne.symm hji) hip
    rw [radialExpandSimplex_weights, radialExpandCoord_other _ _ hj.le]
    have hr0 := radialExpandScale_pos _ (maxWeight_openCore_lt x)
    have hr1 := radialExpandScale_le_one _ (maxWeight_openCore_lt x)
    nlinarith

/-- Contraction recovers every actual strict-core point after expansion. -/
theorem radialContract_radialExpand (x : openCoreTetrahedron) :
    radialContract (radialExpand x) = x := by
  apply Subtype.ext
  change radialContractSimplex (radialExpand x) = x.val
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · have hf : maxWeight (radialExpand x).val ≤ 1 / 2 := by
      change maxWeight (radialExpandSimplex x) ≤ 1 / 2
      rw [radialExpandSimplex_of_le_half x hx]
      exact hx
    rw [radialContractSimplex_of_le_half _ hf]
    exact radialExpandSimplex_of_le_half x hx
  · have hm := lt_of_not_ge hx
    obtain ⟨i, hi⟩ := maxWeight_eq_weight x.val
    have hip : 1 / 2 < x.val.weights i := by linarith [hx]
    have hm1 : 2 * maxWeight x.val - 1 / 2 < 1 := by linarith [maxWeight_openCore_lt x]
    apply Convexity.StdSimplex.ext
    ext j
    rw [radialContractSimplex_weights]
    change radialContractCoord (maxWeight (radialExpandSimplex x))
      ((radialExpandSimplex x).weights j) = x.val.weights j
    rw [maxWeight_radialExpandSimplex_of_half_lt x hm]
    by_cases hji : j = i
    · subst j
      rw [radialExpandSimplex_dominant x i hi hm,
        radialContractCoord_self _ (by linarith) hm1, ← hi]
      ring
    · rw [radialContractCoord_other _ _ (radialExpandSimplex_other_le_half x i j hi hji),
        radialExpandSimplex_weights,
        radialExpandCoord_other _ _ (other_weight_lt_half x.val i j (Ne.symm hji) hip).le,
        ← mul_assoc, radialContractScale_expand_mul _ (maxWeight_openCore_lt x), one_mul]

/-- Expansion recovers every original deleted-vertex point after contraction. -/
theorem radialExpand_radialContract (x : deletedTetrahedron) :
    radialExpand (radialContract x) = x := by
  apply Subtype.ext
  change radialExpandSimplex (radialContract x) = x.val
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · have hg : maxWeight (radialContract x).val ≤ 1 / 2 := by
      change maxWeight (radialContractSimplex x) ≤ 1 / 2
      rw [radialContractSimplex_of_le_half x hx]
      exact hx
    rw [radialExpandSimplex_of_le_half _ hg]
    exact radialContractSimplex_of_le_half x hx
  · have hm := lt_of_not_ge hx
    obtain ⟨i, hi⟩ := maxWeight_eq_weight x.val
    have hip : 1 / 2 < x.val.weights i := by linarith [hx]
    have hm1 : maxWeight x.val / 2 + 1 / 4 < 3 / 4 := by linarith [maxWeight_deleted_lt x]
    apply Convexity.StdSimplex.ext
    ext j
    rw [radialExpandSimplex_weights]
    change radialExpandCoord (maxWeight (radialContractSimplex x))
      ((radialContractSimplex x).weights j) = x.val.weights j
    rw [maxWeight_radialContractSimplex_of_half_lt x hm]
    by_cases hji : j = i
    · subst j
      rw [radialContractSimplex_dominant x i hi hm,
        radialExpandCoord_self _ (by linarith) hm1, ← hi]
      ring
    · rw [radialExpandCoord_other _ _ (radialContractSimplex_other_le_half x i j hi hji),
        radialContractSimplex_weights,
        radialContractCoord_other _ _ (other_weight_lt_half x.val i j (Ne.symm hji) hip).le,
        ← mul_assoc, radialExpandScale_contract_mul _ (maxWeight_deleted_lt x), one_mul]

/-- The same native tetrahedron with its strict cutoff is homeomorphic to its deleted-vertex
carrier. -/
def radialTetrahedronHomeomorph : openCoreTetrahedron ≃ₜ deletedTetrahedron where
  toFun := radialExpand
  invFun := radialContract
  left_inv := radialContract_radialExpand
  right_inv := radialExpand_radialContract
  continuous_toFun := continuous_radialExpand
  continuous_invFun := continuous_radialContract

end TauCeti.FigureEight
