/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialAlgebra

/-!
# Expansion in the same native tetrahedron

The barycentric radial expansion preserves the native simplex, removes the
strict truncation cutoff, and respects every original zero-weight face.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The radial expansion as an actual native standard simplex point. -/
def radialExpandSimplex (x : openCoreTetrahedron) : Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i => radialExpandCoord (maxWeight x.val) (x.val.weights i))
  nonneg i := by
    change 0 ≤ radialExpandCoord (maxWeight x.val) (x.val.weights i)
    exact radialExpandCoord_nonneg _ _ (maxWeight_openCore_lt x) (x.val.weights_nonneg i)
  total := by
    have hs : (∑ i, radialExpandScale (maxWeight x.val) * x.val.weights i) =
        radialExpandScale (maxWeight x.val) := by
      rw [← Finset.mul_sum, Convexity.StdSimplex.total_of_fintype, mul_one]
    have he : (∑ i, max (0 : ℝ) (x.val.weights i - 1 / 2) / (1 - maxWeight x.val)) =
        max 0 (maxWeight x.val - 1 / 2) / (1 - maxWeight x.val) := by
      simpa only [div_eq_mul_inv, Finset.sum_mul] using
        congrArg (fun r : ℝ => r / (1 - maxWeight x.val)) (sum_weight_excess x.val)
    have ht : (∑ i, radialExpandCoord (maxWeight x.val) (x.val.weights i)) = 1 := by
      simp only [radialExpandCoord, Finset.sum_add_distrib]
      rw [hs, he]
      dsimp [radialExpandScale]
      ring
    simpa [Finsupp.sum_fintype] using ht

/-- The actual expanded simplex retains the specified native barycentric formula. -/
@[simp] theorem radialExpandSimplex_weights (x : openCoreTetrahedron) (i : Fin 4) :
    (radialExpandSimplex x).weights i = radialExpandCoord (maxWeight x.val) (x.val.weights i) := by
  simp [radialExpandSimplex]

/-- Away from all original vertex cones, expansion is the identity on the actual simplex. -/
theorem radialExpandSimplex_of_le_half (x : openCoreTetrahedron) (hx : maxWeight x.val ≤ 1 / 2) :
    radialExpandSimplex x = x.val := by
  apply Convexity.StdSimplex.ext
  ext i
  rw [radialExpandSimplex_weights]
  exact radialExpandCoord_of_le_half _ _ hx (weight_le_maxWeight x.val i)

/-- A dominant native vertex expands by the affine radial formula. -/
theorem radialExpandSimplex_dominant (x : openCoreTetrahedron) (i : Fin 4)
    (hi : maxWeight x.val = x.val.weights i) (hx : 1 / 2 < maxWeight x.val) :
    (radialExpandSimplex x).weights i = 2 * maxWeight x.val - 1 / 2 := by
  rw [radialExpandSimplex_weights, ← hi]
  exact radialExpandCoord_self _ hx (maxWeight_openCore_lt x)

/-- The radial maximum of an expanded native vertex cone is the expanded dominant weight. -/
theorem maxWeight_radialExpandSimplex_of_half_lt (x : openCoreTetrahedron)
    (hx : 1 / 2 < maxWeight x.val) :
    maxWeight (radialExpandSimplex x) = 2 * maxWeight x.val - 1 / 2 := by
  obtain ⟨i, hi⟩ := maxWeight_eq_weight x.val
  have hip : 1 / 2 < x.val.weights i := by linarith
  have he := radialExpandSimplex_dominant x i hi hx
  apply le_antisymm
  · apply maxWeight_le
    intro j
    by_cases hji : j = i
    · subst j
      exact he.le
    · have hj := other_weight_lt_half x.val i j (Ne.symm hji) hip
      rw [radialExpandSimplex_weights, radialExpandCoord_other _ _ hj.le]
      have hr0 := radialExpandScale_pos _ (maxWeight_openCore_lt x)
      have hr1 := radialExpandScale_le_one _ (maxWeight_openCore_lt x)
      have hj0 := x.val.weights_nonneg j
      nlinarith
  · rw [← he]
    exact weight_le_maxWeight (radialExpandSimplex x) i

/-- Expansion stays below every original ideal vertex. -/
theorem maxWeight_radialExpandSimplex_lt_one (x : openCoreTetrahedron) :
    maxWeight (radialExpandSimplex x) < 1 := by
  by_cases hx : maxWeight x.val ≤ 1 / 2
  · rw [radialExpandSimplex_of_le_half x hx]
    linarith
  · rw [maxWeight_radialExpandSimplex_of_half_lt x (lt_of_not_ge hx)]
    linarith [maxWeight_openCore_lt x]

/-- The actual expansion takes a strict-core point into the original deleted-vertex carrier. -/
def radialExpand (x : openCoreTetrahedron) : deletedTetrahedron :=
  ⟨radialExpandSimplex x, fun i =>
    (weight_le_maxWeight (radialExpandSimplex x) i).trans_lt (maxWeight_radialExpandSimplex_lt_one x)⟩

/-- The radial expansion is continuous as a map into the original native simplex. -/
theorem continuous_radialExpandSimplex : Continuous radialExpandSimplex := by
  have hm : Continuous (fun x : openCoreTetrahedron => maxWeight x.val) :=
    continuous_maxWeight.comp continuous_subtypeVal
  have hc (r : ℝ) : Continuous (fun _ : openCoreTetrahedron => r) := continuous_const
  have hd : Continuous (fun x : openCoreTetrahedron => 1 - maxWeight x.val) := (hc 1).sub hm
  have hn (x : openCoreTetrahedron) : 1 - maxWeight x.val ≠ 0 := by
    linarith [maxWeight_openCore_lt x]
  have hr : Continuous (fun x : openCoreTetrahedron => radialExpandScale (maxWeight x.val)) :=
    (hc 1).sub (((hc 0).max (hm.sub (hc (1 / 2)))).div hd hn)
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro i
  have hi : Continuous (fun x : openCoreTetrahedron => x.val.weights i) :=
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtypeVal
  have hcoord : Continuous (fun x : openCoreTetrahedron =>
      radialExpandCoord (maxWeight x.val) (x.val.weights i)) :=
    (hr.mul hi).add (((hc 0).max (hi.sub (hc (1 / 2)))).div hd hn)
  convert hcoord using 1
  ext x
  exact radialExpandSimplex_weights x i

/-- Expansion is continuous into the same original deleted-vertex tetrahedron. -/
theorem continuous_radialExpand : Continuous radialExpand :=
  continuous_radialExpandSimplex.subtype_mk _

/-- Expansion preserves exactly each original inherited-face equation. -/
theorem radialExpand_weights_eq_zero_iff (x : openCoreTetrahedron) (i : Fin 4) :
    (radialExpand x).val.weights i = 0 ↔ x.val.weights i = 0 :=
  radialExpandCoord_eq_zero_iff _ _ (maxWeight_openCore_lt x) (x.val.weights_nonneg i)

/-- The prescribed original affine map restricted to the strict compact-core carrier. -/
def openCoreFaceMap (f : Fin 4) (x : openCoreTetrahedron) : openCoreTetrahedron :=
  ⟨simplexFaceMap f x.val, simplexFaceMap_mem_openCore f x.val x.property⟩

/-- The radial expansion commutes with every original prescribed affine face map. -/
theorem radialExpandSimplex_faceMap (f : Fin 4) (x : openCoreTetrahedron) :
    radialExpandSimplex (openCoreFaceMap f x) = simplexFaceMap f (radialExpandSimplex x) := by
  apply Convexity.StdSimplex.ext
  ext i
  obtain ⟨j, rfl⟩ := (facePerm f).surjective i
  rw [radialExpandSimplex_weights, simplexFaceMap_weights, radialExpandSimplex_weights]
  change radialExpandCoord (maxWeight (simplexFaceMap f x.val))
    ((simplexFaceMap f x.val).weights (facePerm f j)) = _
  rw [maxWeight_simplexFaceMap, simplexFaceMap_weights]

end TauCeti.FigureEight
