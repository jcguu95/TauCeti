/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Edges
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Linear coordinates for the six-sector edge fan

The consecutive primitive hexagonal rays give determinant-one linear charts
for the six actual sectors. The auxiliary plane coordinates are not assumed to
be the original quotient: their identification with native edge neighborhoods
requires the prescribed sector paths and the original quotient topology.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Six primitive oriented rays for unfolding the actual cyclic edge sectors. -/
def edgeFanRay (n : Fin 6) : Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![-1, 1], ![-1, 0], ![0, -1], ![1, -1]] n

/-- Consecutive rays have determinant one, including the final-to-first seam. -/
theorem edgeFanRay_det (n : Fin 6) :
    edgeFanRay n 0 * edgeFanRay (n + 1) 1 - edgeFanRay (n + 1) 0 * edgeFanRay n 1 = 1 := by
  fin_cases n <;> norm_num [edgeFanRay]

/-- The affine-linear plane unfolding of the two native transverse sector coordinates. -/
def edgeFanLinearMap (n : Fin 6) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => x 0 * edgeFanRay n k + x 1 * edgeFanRay (n + 1) k

/-- The inverse determinant-one native transverse coordinates in each unfolded plane sector. -/
def edgeFanLinearInverse (n : Fin 6) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![edgeFanRay (n + 1) 1 * y 0 - edgeFanRay (n + 1) 0 * y 1,
    edgeFanRay n 0 * y 1 - edgeFanRay n 1 * y 0]

/-- Each six-sector plane unfolding has the stated exact linear left inverse. -/
theorem edgeFanLinear_left_inv (n : Fin 6) (x : Fin 2 → ℝ) :
    edgeFanLinearInverse n (edgeFanLinearMap n x) = x := by
  ext k
  fin_cases n <;> fin_cases k <;> norm_num [edgeFanLinearMap, edgeFanLinearInverse, edgeFanRay]

/-- Each six-sector plane unfolding has the stated exact linear right inverse. -/
theorem edgeFanLinear_right_inv (n : Fin 6) (y : Fin 2 → ℝ) :
    edgeFanLinearMap n (edgeFanLinearInverse n y) = y := by
  ext k
  fin_cases n <;> fin_cases k <;> norm_num [edgeFanLinearMap, edgeFanLinearInverse, edgeFanRay]

/-- The native linear fan map is continuous in the actual coordinate-plane topology. -/
theorem continuous_edgeFanLinearMap (n : Fin 6) : Continuous (edgeFanLinearMap n) := by
  apply continuous_pi
  intro k
  exact ((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)

/-- The native inverse linear fan coordinates are continuous on the actual coordinate plane. -/
theorem continuous_edgeFanLinearInverse (n : Fin 6) : Continuous (edgeFanLinearInverse n) := by
  apply continuous_pi
  intro k
  fin_cases k
  · exact (continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply
    1))
  · exact (continuous_const.mul (continuous_apply 1)).sub (continuous_const.mul (continuous_apply
    0))

/-- Each actual sector's transverse plane coordinates have an exact determinant-one linear
homeomorphism. -/
def edgeFanLinearHomeomorph (n : Fin 6) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun := edgeFanLinearMap n
  invFun := edgeFanLinearInverse n
  left_inv := edgeFanLinear_left_inv n
  right_inv := edgeFanLinear_right_inv n
  continuous_toFun := continuous_edgeFanLinearMap n
  continuous_invFun := continuous_edgeFanLinearInverse n

/-- The exit ray of one native sector is exactly the entry ray of the next prescribed sector. -/
theorem edgeFanLinear_seam (n : Fin 6) (t : ℝ) :
    edgeFanLinearMap n ![0, t] = edgeFanLinearMap (n + 1) ![t, 0] := by
  ext k
  simp [edgeFanLinearMap]

end TauCeti.FigureEight
