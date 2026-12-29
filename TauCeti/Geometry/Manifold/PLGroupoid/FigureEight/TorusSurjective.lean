/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Triangle

/-!
# The affine boundary quotient covers the native torus

The eight fundamental triangles cover the full rectangular region. The original
triangle-side quotient therefore maps onto the native torus with periods one and four.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The two original tetrahedra's row assignments are involutive permutations. -/
theorem tileRow_involutive (b : Bool) (r : Fin 4) : tileRow b (tileRow b r) = r := by
  revert b r
  decide

/-- Either diagonal half of a fundamental square contains any point of that square. -/
theorem tileTriangle_cover_of_row (r : Fin 4) (z : Fin 2 → ℝ)
    (hu : 0 ≤ z 0 ∧ z 0 ≤ 1) (hv : (r : ℝ) ≤ z 1 ∧ z 1 ≤ (r : ℝ) + 1) :
    ∃ b : Bool, ∃ i : Fin 4, z ∈ tileTriangle b i := by
  by_cases hd : z 0 + z 1 - (r : ℝ) ≤ 1
  · refine ⟨false, tileRow false r, ?_⟩
    change 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ (tileRow false (tileRow false r) : ℝ) ≤ z 1 ∧
      z 1 ≤ (tileRow false (tileRow false r) : ℝ) + 1 ∧ z 0 + z 1 -
        (tileRow false (tileRow false r) : ℝ) ≤ 1
    rw [tileRow_involutive]
    exact ⟨hu.1, hu.2, hv.1, hv.2, hd⟩
  · refine ⟨true, tileRow true r, ?_⟩
    change 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ (tileRow true (tileRow true r) : ℝ) ≤ z 1 ∧
      z 1 ≤ (tileRow true (tileRow true r) : ℝ) + 1 ∧ 1 ≤ z 0 + z 1 -
        (tileRow true (tileRow true r) : ℝ)
    rw [tileRow_involutive]
    exact ⟨hu.1, hu.2, hv.1, hv.2, le_of_lt (lt_of_not_ge hd)⟩

/-- The eight closed fundamental triangles cover the full one-by-four rectangle. -/
theorem tileTriangle_cover (z : Fin 2 → ℝ) (hu0 : 0 ≤ z 0) (hu1 : z 0 ≤ 1)
    (hv0 : 0 ≤ z 1) (hv4 : z 1 ≤ 4) : ∃ b : Bool, ∃ i : Fin 4, z ∈ tileTriangle b i := by
  by_cases hv1 : z 1 ≤ 1
  · apply tileTriangle_cover_of_row 0 z ⟨hu0, hu1⟩
    norm_num
    exact ⟨hv0, hv1⟩
  by_cases hv2 : z 1 ≤ 2
  · apply tileTriangle_cover_of_row 1 z ⟨hu0, hu1⟩
    constructor <;> norm_num at * <;> linarith
  by_cases hv3 : z 1 ≤ 3
  · apply tileTriangle_cover_of_row 2 z ⟨hu0, hu1⟩
    constructor <;> norm_num at * <;> linarith
  apply tileTriangle_cover_of_row 3 z ⟨hu0, hu1⟩
  constructor <;> norm_num at * <;> linarith

/-- Only the zero or four-unit vertical displacement normalizes any original triangle. -/
theorem tileShift_zero_or_four (b : Bool) (i : Fin 4) : tileShift b i = 0 ∨ tileShift b i = 4 := by
  revert b i
  decide

/-- Normalizing an original affine triangle leaves its native torus image unchanged. -/
theorem truncationFaceTorusMap_tileDevelopment (b : Bool) (i : Fin 4) (x : truncationFace i) :
    truncationFaceTorusMap b i x =
      (((tileDevelopment b i x.val.weights 0 : ℝ) : AddCircle (1 : ℝ)),
        ((tileDevelopment b i x.val.weights 1 : ℝ) : AddCircle (4 : ℝ))) := by
  apply Prod.ext
  · rfl
  · change ((boundaryDevelopment b i x.val.weights 1 : ℝ) : AddCircle (4 : ℝ)) =
      ((boundaryDevelopment b i x.val.weights 1 + (tileShift b i : ℝ) : ℝ) : AddCircle (4 : ℝ))
    rw [AddCircle.coe_add]
    have hz : ((tileShift b i : ℝ) : AddCircle (4 : ℝ)) = 0 := by
      rcases tileShift_zero_or_four b i with h | h
      · rw [h, Int.cast_zero]
        exact AddCircle.coe_zero (4 : ℝ)
      · rw [h, Int.cast_ofNat]
        exact AddCircle.coe_period (4 : ℝ)
    rw [hz, add_zero]

/-- The actual eight-triangle boundary quotient maps onto the native rectangular torus. -/
theorem boundaryLinkTorusMap_surjective : Function.Surjective boundaryLinkTorusMap := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  intro z
  let u := AddCircle.equivIco (1 : ℝ) 0 z.1
  let v := AddCircle.equivIco (4 : ℝ) 0 z.2
  let x : Fin 2 → ℝ := ![u.val, v.val]
  have hu1 : u.val < 1 := by simpa only [zero_add] using u.property.2
  have hv4 : v.val < 4 := by simpa only [zero_add] using v.property.2
  obtain ⟨b, i, hx⟩ := tileTriangle_cover x u.property.1
    (le_of_lt hu1) v.property.1 (le_of_lt hv4)
  let q : tileTriangle b i := ⟨x, hx⟩
  let p := (tileDevelopmentHomeomorph b i).symm q
  refine ⟨Quotient.mk _ (b, ⟨i, p⟩), ?_⟩
  change truncationFaceTorusMap b i p = z
  rw [truncationFaceTorusMap_tileDevelopment]
  have hp : tileDevelopment b i p.val.weights = x :=
    congrArg Subtype.val ((tileDevelopmentHomeomorph b i).apply_symm_apply q)
  rw [hp]
  apply Prod.ext
  · exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  · exact AddCircle.coe_equivIco (p := (4 : ℝ)) (a := 0)

end TauCeti.FigureEight
