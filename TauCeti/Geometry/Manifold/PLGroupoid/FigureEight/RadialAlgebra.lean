/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Radius

/-!
# The radial expansion and contraction formulas

Below radial level one half the coordinates are unchanged. In each disjoint
vertex cone, expansion sends the dominant weight m to 2m − 1/2; contraction
sends it to m/2 + 1/4. Transverse weights are scaled by reciprocal factors.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The transverse expansion factor for the strict three-quarter cutoff. -/
def radialExpandScale (m : ℝ) : ℝ := 1 - max 0 (m - 1 / 2) / (1 - m)

/-- The transverse contraction factor on the original deleted-vertex tetrahedron. -/
def radialContractScale (m : ℝ) : ℝ := 1 + max 0 (m - 1 / 2) / (2 * (1 - m))

/-- Expansion of one original barycentric coordinate at radial maximum m. -/
def radialExpandCoord (m w : ℝ) : ℝ :=
  radialExpandScale m * w + max 0 (w - 1 / 2) / (1 - m)

/-- Contraction of one original barycentric coordinate at radial maximum m. -/
def radialContractCoord (m w : ℝ) : ℝ :=
  radialContractScale m * w - max 0 (w - 1 / 2) / (2 * (1 - m))

/-- Expansion has a strictly positive transverse factor before the common cutoff. -/
theorem radialExpandScale_pos (m : ℝ) (hm : m < 3 / 4) : 0 < radialExpandScale m := by
  have hd : 0 < 1 - m := by linarith
  have hn : max (0 : ℝ) (m - 1 / 2) < 1 - m :=
    max_lt_iff.mpr ⟨hd, by linarith⟩
  have h := (div_lt_one hd).mpr hn
  dsimp [radialExpandScale]
  linarith

/-- Expansion cannot increase a transverse weight. -/
theorem radialExpandScale_le_one (m : ℝ) (hm : m < 3 / 4) : radialExpandScale m ≤ 1 := by
  have h : 0 ≤ max (0 : ℝ) (m - 1 / 2) / (1 - m) :=
    div_nonneg (le_max_left _ _) (by linarith)
  dsimp [radialExpandScale]
  linarith

/-- Contraction has transverse factor at least one before the deleted ideal vertex. -/
theorem one_le_radialContractScale (m : ℝ) (hm : m < 1) : 1 ≤ radialContractScale m := by
  have h : 0 ≤ max (0 : ℝ) (m - 1 / 2) / (2 * (1 - m)) :=
    div_nonneg (le_max_left _ _) (by linarith)
  dsimp [radialContractScale]
  linarith

/-- All original coordinates remain nonnegative under expansion. -/
theorem radialExpandCoord_nonneg (m w : ℝ) (hm : m < 3 / 4) (hw : 0 ≤ w) :
    0 ≤ radialExpandCoord m w := by
  exact add_nonneg (mul_nonneg (radialExpandScale_pos m hm).le hw)
    (div_nonneg (le_max_left _ _) (by linarith))

/-- Expansion is the identity outside the disjoint original vertex cones. -/
theorem radialExpandCoord_of_le_half (m w : ℝ) (hm : m ≤ 1 / 2) (hw : w ≤ m) :
    radialExpandCoord m w = w := by
  have hm0 : max (0 : ℝ) (m - 1 / 2) = 0 := max_eq_left (by linarith)
  have hw0 : max (0 : ℝ) (w - 1 / 2) = 0 := max_eq_left (by linarith)
  dsimp only [radialExpandCoord, radialExpandScale]
  rw [hm0, hw0]
  simp

/-- Contraction is the identity outside the disjoint original vertex cones. -/
theorem radialContractCoord_of_le_half (m w : ℝ) (hm : m ≤ 1 / 2) (hw : w ≤ m) :
    radialContractCoord m w = w := by
  have hm0 : max (0 : ℝ) (m - 1 / 2) = 0 := max_eq_left (by linarith)
  have hw0 : max (0 : ℝ) (w - 1 / 2) = 0 := max_eq_left (by linarith)
  dsimp only [radialContractCoord, radialContractScale]
  rw [hm0, hw0]
  simp

/-- The dominant native vertex weight expands by the affine radial formula. -/
theorem radialExpandCoord_self (m : ℝ) (hm0 : 1 / 2 < m) (hm1 : m < 3 / 4) :
    radialExpandCoord m m = 2 * m - 1 / 2 := by
  have hd : 1 - m ≠ 0 := by linarith
  simp only [radialExpandCoord, radialExpandScale, max_eq_right (by linarith : 0 ≤ m - 1 / 2)]
  field_simp
  ring

/-- The dominant native vertex weight contracts by the inverse affine radial formula. -/
theorem radialContractCoord_self (m : ℝ) (hm0 : 1 / 2 < m) (hm1 : m < 1) :
    radialContractCoord m m = m / 2 + 1 / 4 := by
  have hd : 1 - m ≠ 0 := by linarith
  simp only [radialContractCoord, radialContractScale,
    max_eq_right (by linarith : 0 ≤ m - 1 / 2)]
  field_simp
  ring

/-- A transverse expansion coordinate receives only the common scale factor. -/
theorem radialExpandCoord_other (m w : ℝ) (hw : w ≤ 1 / 2) :
    radialExpandCoord m w = radialExpandScale m * w := by
  dsimp only [radialExpandCoord]
  rw [max_eq_left (by linarith : w - 1 / 2 ≤ 0)]
  simp

/-- A transverse contraction coordinate receives only the common scale factor. -/
theorem radialContractCoord_other (m w : ℝ) (hw : w ≤ 1 / 2) :
    radialContractCoord m w = radialContractScale m * w := by
  dsimp only [radialContractCoord]
  rw [max_eq_left (by linarith : w - 1 / 2 ≤ 0)]
  simp

/-- The expansion followed by contraction uses reciprocal transverse factors. -/
theorem radialContractScale_expand_mul (m : ℝ) (hm1 : m < 3 / 4) :
    radialContractScale (2 * m - 1 / 2) * radialExpandScale m = 1 := by
  by_cases hm0 : m ≤ 1 / 2
  · simp only [radialExpandScale, radialContractScale,
      max_eq_left (by linarith : m - 1 / 2 ≤ 0),
      max_eq_left (by linarith : 2 * m - 1 / 2 - 1 / 2 ≤ 0),
      zero_div, sub_zero, add_zero, one_mul]
  · have hz : 0 ≤ m - 1 / 2 := by linarith [lt_of_not_ge hm0]
    have ht : 0 ≤ 2 * m - 1 / 2 - 1 / 2 := by linarith [hz]
    have hd1 : 1 - m ≠ 0 := by linarith
    have hd3 : 3 - m * 4 ≠ 0 := by linarith
    simp only [radialExpandScale, radialContractScale,
      max_eq_right hz,
      max_eq_right ht]
    field_simp
    ring_nf
    field_simp [hd3]
    ring

/-- The contraction followed by expansion uses reciprocal transverse factors. -/
theorem radialExpandScale_contract_mul (m : ℝ) (hm1 : m < 1) :
    radialExpandScale (m / 2 + 1 / 4) * radialContractScale m = 1 := by
  by_cases hm0 : m ≤ 1 / 2
  · simp only [radialExpandScale, radialContractScale,
      max_eq_left (by linarith : m - 1 / 2 ≤ 0),
      max_eq_left (by linarith : m / 2 + 1 / 4 - 1 / 2 ≤ 0),
      zero_div, sub_zero, add_zero, one_mul]
  · have hz : 0 ≤ m - 1 / 2 := by linarith [lt_of_not_ge hm0]
    have ht : 0 ≤ m / 2 + 1 / 4 - 1 / 2 := by linarith [hz]
    have hd1 : 1 - m ≠ 0 := by linarith
    have hd3 : 6 - m * 4 ≠ 0 := by linarith
    simp only [radialExpandScale, radialContractScale,
      max_eq_right hz,
      max_eq_right ht]
    field_simp
    ring_nf
    field_simp [hd3]
    ring

/-- Expansion preserves every original inherited face's zero-weight equation. -/
theorem radialExpandCoord_eq_zero_iff (m w : ℝ) (hm : m < 3 / 4) :
    radialExpandCoord m w = 0 ↔ w = 0 := by
  by_cases hw : w ≤ 1 / 2
  · rw [radialExpandCoord_other m w hw, mul_eq_zero]
    simp [(radialExpandScale_pos m hm).ne']
  · constructor
    · intro h
      have hp := radialExpandScale_pos m hm
      have hw0 : 0 < w := by linarith
      have hmul := mul_pos hp hw0
      have he : 0 ≤ max (0 : ℝ) (w - 1 / 2) / (1 - m) :=
        div_nonneg (le_max_left _ _) (by linarith)
      dsimp [radialExpandCoord] at h
      exfalso
      linarith
    · rintro rfl
      norm_num [radialExpandCoord]

end TauCeti.FigureEight
