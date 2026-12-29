/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusSurjective

/-!
# Canonical triangle representatives in the periodic rectangle

Lower triangles retain their diagonal and lower/left edges while excluding their
two noncanonical vertices. Upper triangles retain only their interiors. Such
representatives are uniquely determined by their actual native torus images.
The existence of these representatives still requires the prescribed side paths.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The representatives selected in each lower or upper fundamental triangle. -/
def triangleCanonical (b : Bool) (z : Convexity.StdSimplex ℝ (Fin 3)) : Prop :=
  if b then ∀ j, 0 < z.weights j else z.weights 1 < 1 ∧ z.weights 2 < 1

/-- The ordered triangle point as an actual original boundary piece. -/
def orderedBoundaryPiece (b : Bool) (i : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 3)) :
    BoundaryPieces := (b, ⟨i, tileTriangleMap b i z⟩)

/-- A canonical ordered triangle lies in the half-open unit-height row. -/
theorem canonical_tileDevelopment_row (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) (hz : triangleCanonical b z) :
    tileDevelopment b i (tileTriangleMap b i z).val.weights 0 ∈ Ico (0 : ℝ) 1 ∧
    tileDevelopment b i (tileTriangleMap b i z).val.weights 1 ∈
      Ico (tileRow b i : ℝ) ((tileRow b i : ℝ) + 1) := by
  have hs : z.weights 0 + z.weights 1 + z.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using z.total_of_fintype
  have h1 := z.weights_nonneg 1
  have h2 := z.weights_nonneg 2
  rw [tileTriangleMap_tileDevelopment]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · exact ⟨⟨h1, hz.1⟩, by change _ ≤ _ ∧ _ < _; constructor <;> linarith [hz.2]⟩
  · have hp0 := hz 0
    have hp1 := hz 1
    have hp2 := hz 2
    change (0 ≤ 1 - z.weights 2 ∧ 1 - z.weights 2 < 1) ∧
      ((tileRow true i : ℝ) ≤ (tileRow true i : ℝ) + 1 - z.weights 1 ∧
      (tileRow true i : ℝ) + 1 - z.weights 1 < (tileRow true i : ℝ) + 1)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every canonical original triangle lies in the global half-open fundamental rectangle. -/
theorem canonical_tileDevelopment_rectangle (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) (hz : triangleCanonical b z) :
    tileDevelopment b i (tileTriangleMap b i z).val.weights 0 ∈ Ico (0 : ℝ) 1 ∧
    tileDevelopment b i (tileTriangleMap b i z).val.weights 1 ∈ Ico (0 : ℝ) 4 := by
  obtain ⟨hu, hv⟩ := canonical_tileDevelopment_row b i z hz
  refine ⟨hu, ?_⟩
  have hr0 : (0 : ℝ) ≤ (tileRow b i : ℝ) := by positivity
  have hr3 : (tileRow b i : ℝ) ≤ 3 := by
    exact_mod_cast (show (tileRow b i).val ≤ 3 by omega)
  exact ⟨by linarith [hv.1, hr0], by linarith [hv.2]⟩

/-- Distinct half-open integer rows in the four-unit rectangle do not overlap. -/
theorem tileRow_eq_of_mem_Ico (r s : Fin 4) (v : ℝ)
    (hr : v ∈ Ico (r : ℝ) ((r : ℝ) + 1))
    (hs : v ∈ Ico (s : ℝ) ((s : ℝ) + 1)) : r = s := by
  fin_cases r <;> fin_cases s <;> norm_num at * <;> linarith

/-- Canonical boundary representatives with the same torus image have equal plane developments. -/
theorem canonical_torus_development_eq (b c : Bool) (i j : Fin 4)
    (x y : Convexity.StdSimplex ℝ (Fin 3))
    (hx : triangleCanonical b x) (hy : triangleCanonical c y)
    (h : boundaryPiecesTorusMap (orderedBoundaryPiece b i x) =
      boundaryPiecesTorusMap (orderedBoundaryPiece c j y)) :
    tileDevelopment b i (tileTriangleMap b i x).val.weights =
      tileDevelopment c j (tileTriangleMap c j y).val.weights := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨hx0, hx1⟩ := canonical_tileDevelopment_rectangle b i x hx
  obtain ⟨hy0, hy1⟩ := canonical_tileDevelopment_rectangle c j y hy
  change truncationFaceTorusMap b i (tileTriangleMap b i x) =
    truncationFaceTorusMap c j (tileTriangleMap c j y) at h
  rw [truncationFaceTorusMap_tileDevelopment, truncationFaceTorusMap_tileDevelopment] at h
  ext a
  fin_cases a
  · change tileDevelopment b i (tileTriangleMap b i x).val.weights 0 =
      tileDevelopment c j (tileTriangleMap c j y).val.weights 0
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by simpa only [zero_add] using hx0) (by simpa only [zero_add] using hy0)).mp
        (congrArg Prod.fst h)
  · change tileDevelopment b i (tileTriangleMap b i x).val.weights 1 =
      tileDevelopment c j (tileTriangleMap c j y).val.weights 1
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (4 : ℝ)) (a := 0)
      (by simpa only [zero_add] using hx1) (by simpa only [zero_add] using hy1)).mp
        (congrArg Prod.snd h)

/-- Canonical representatives with the same plane point belong to the same lower or upper tile. -/
theorem canonical_development_bool_eq (b c : Bool) (i j : Fin 4)
    (x y : Convexity.StdSimplex ℝ (Fin 3))
    (hx : triangleCanonical b x) (hy : triangleCanonical c y)
    (h : tileDevelopment b i (tileTriangleMap b i x).val.weights =
      tileDevelopment c j (tileTriangleMap c j y).val.weights)
    : b = c := by
  have hxi := (canonical_tileDevelopment_row b i x hx).2
  have hyj := (canonical_tileDevelopment_row c j y hy).2
  rw [← h] at hyj
  have hr := tileRow_eq_of_mem_Ico (tileRow b i) (tileRow c j) _ hxi hyj
  have hxsum : x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using x.total_of_fintype
  have hysum : y.weights 0 + y.weights 1 + y.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using y.total_of_fintype
  have hx0 := x.weights_nonneg 0
  have hy0 := y.weights_nonneg 0
  rw [tileTriangleMap_tileDevelopment, tileTriangleMap_tileDevelopment] at h
  have hu := congrFun h 0
  have hv := congrFun h 1
  cases b <;> cases c
  · rfl
  · have hp := hy 0
    simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu hv
    rw [← hr] at hv
    linarith
  · have hp := hx 0
    simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu hv
    rw [← hr] at hv
    linarith
  · rfl

/-- A canonical original boundary representative is uniquely determined by its native torus image.
-/
theorem canonical_torus_injective (b c : Bool) (i j : Fin 4)
    (x y : Convexity.StdSimplex ℝ (Fin 3))
    (hx : triangleCanonical b x) (hy : triangleCanonical c y)
    (h : boundaryPiecesTorusMap (orderedBoundaryPiece b i x) =
      boundaryPiecesTorusMap (orderedBoundaryPiece c j y)) : b = c ∧ i = j ∧ x = y := by
  have he := canonical_torus_development_eq b c i j x y hx hy h
  have hxi := (canonical_tileDevelopment_row b i x hx).2
  have hyj := (canonical_tileDevelopment_row c j y hy).2
  rw [← he] at hyj
  have hr := tileRow_eq_of_mem_Ico (tileRow b i) (tileRow c j) _ hxi hyj
  have hbc := canonical_development_bool_eq b c i j x y hx hy he
  subst c
  have hij : i = j := by
    calc
      i = tileRow b (tileRow b i) := (tileRow_involutive b i).symm
      _ = tileRow b (tileRow b j) := congrArg (tileRow b) hr
      _ = j := tileRow_involutive b j
  subst j
  refine ⟨rfl, rfl, ?_⟩
  apply (tileTriangleHomeomorph b i).injective
  apply (tileDevelopmentHomeomorph b i).injective
  exact Subtype.ext he

end TauCeti.FigureEight
