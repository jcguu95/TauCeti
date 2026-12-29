/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeFan
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The actual six-orthant fan quotient

The six determinant-one unfoldings identify the quotient of closed orthants by
successive exit-to-entry rays with the coordinate plane. This auxiliary fan is
proved from its own generators and quotient topology; its later identification
with the original simplex edge neighborhoods remains a separate requirement.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The two nonnegative transverse barycentric coordinates of one edge sector. -/
abbrev EdgeOrthant := {x : Fin 2 → ℝ // ∀ k, 0 ≤ x k}

/-- The six closed transverse orthants before the prescribed cyclic ray gluing. -/
abbrev EdgeFanPieces := Fin 6 × EdgeOrthant

/-- The exit-to-entry ray generator of the six-sector fan. -/
inductive EdgeFanSeam : EdgeFanPieces → EdgeFanPieces → Prop
  | glue (n : Fin 6) (t : ℝ) (ht : 0 ≤ t) :
      EdgeFanSeam (n, ⟨![0, t], by intro k; fin_cases k <;> simp [ht]⟩)
        (n + 1, ⟨![t, 0], by intro k; fin_cases k <;> simp [ht]⟩)

/-- The native quotient of the six closed orthants by successive shared rays. -/
abbrev EdgeFanQuotient := Quotient (Relation.EqvGen.setoid EdgeFanSeam)

/-- The exact possible intersections of two unfolded closed orthants. -/
def EdgeFanFiber (n m : Fin 6) (x y : Fin 2 → ℝ) : Prop :=
  (n = m ∧ x = y) ∨
  (m = n + 1 ∧ x 0 = 0 ∧ y 1 = 0 ∧ x 1 = y 0) ∨
  (n = m + 1 ∧ y 0 = 0 ∧ x 1 = 0 ∧ x 0 = y 1) ∨
  (x = 0 ∧ y = 0)

/-- Exact closed-cone intersections with the sector numbered 0. -/
theorem edgeFanLinear_fiber_0 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 0 x = edgeFanLinearMap m y) : EdgeFanFiber 0 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 0).injective h⟩
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))

/-- Exact closed-cone intersections with the sector numbered 1. -/
theorem edgeFanLinear_fiber_1 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 1 x = edgeFanLinearMap m y) : EdgeFanFiber 1 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 1).injective h⟩
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))

/-- Exact closed-cone intersections with the sector numbered 2. -/
theorem edgeFanLinear_fiber_2 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 2 x = edgeFanLinearMap m y) : EdgeFanFiber 2 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 2).injective h⟩
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))

/-- Exact closed-cone intersections with the sector numbered 3. -/
theorem edgeFanLinear_fiber_3 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 3 x = edgeFanLinearMap m y) : EdgeFanFiber 3 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 3).injective h⟩
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))

/-- Exact closed-cone intersections with the sector numbered 4. -/
theorem edgeFanLinear_fiber_4 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 4 x = edgeFanLinearMap m y) : EdgeFanFiber 4 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 4).injective h⟩
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)

/-- Exact closed-cone intersections with the sector numbered 5. -/
theorem edgeFanLinear_fiber_5 (m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap 5 x = edgeFanLinearMap m y) : EdgeFanFiber 5 m x y := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  fin_cases m
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    have hz : x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Or.inr (Or.inr (Or.inr ⟨funext (by intro k; fin_cases k; exact hz.1; exact hz.2.1),
      funext (by intro k; fin_cases k; exact hz.2.2.1; exact hz.2.2.2)⟩))
  · norm_num [edgeFanLinearMap, edgeFanRay] at h0 h1
    exact Or.inr (Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, (edgeFanLinearHomeomorph 5).injective h⟩

/-- Equality in the unfolded plane has exactly the native shared-ray or origin possibilities. -/
theorem edgeFanLinear_fiber (n m : Fin 6) (x y : Fin 2 → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (h : edgeFanLinearMap n x = edgeFanLinearMap m y) : EdgeFanFiber n m x y := by
  fin_cases n
  · exact edgeFanLinear_fiber_0 m x y hx hy h
  · exact edgeFanLinear_fiber_1 m x y hx hy h
  · exact edgeFanLinear_fiber_2 m x y hx hy h
  · exact edgeFanLinear_fiber_3 m x y hx hy h
  · exact edgeFanLinear_fiber_4 m x y hx hy h
  · exact edgeFanLinear_fiber_5 m x y hx hy h

/-- The common origin in each native closed orthant. -/
def edgeOrthantZero : EdgeOrthant := ⟨0, by simp⟩

/-- Successive native ray generators also identify their common origins. -/
theorem edgeFanSeam_zero (n : Fin 6) :
    Relation.EqvGen EdgeFanSeam (n, edgeOrthantZero) (n + 1, edgeOrthantZero) := by
  convert Relation.EqvGen.rel _ _ (EdgeFanSeam.glue n 0 le_rfl) using 1 <;>
    congr 1 <;> apply Subtype.ext <;> funext k <;> fin_cases k <;> rfl

/-- The six native orthant origins are connected by the actual prescribed generators. -/
theorem edgeFanSeam_origin (n : Fin 6) :
    Relation.EqvGen EdgeFanSeam (n, edgeOrthantZero) (0, edgeOrthantZero) := by
  have h1 := (edgeFanSeam_zero 0).symm
  have h2 := Relation.EqvGen.trans _ _ _ (edgeFanSeam_zero 1).symm h1
  have h3 := Relation.EqvGen.trans _ _ _ (edgeFanSeam_zero 2).symm h2
  have h4 := Relation.EqvGen.trans _ _ _ (edgeFanSeam_zero 3).symm h3
  have h5 := Relation.EqvGen.trans _ _ _ (edgeFanSeam_zero 4).symm h4
  fin_cases n
  · exact Relation.EqvGen.refl _
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The native closed-orthant unfolding in the actual coordinate-plane topology. -/
def edgeFanPieceMap (x : EdgeFanPieces) : Fin 2 → ℝ := edgeFanLinearMap x.1 x.2.val

/-- The closed-orthant unfolding is constant on all the prescribed cyclic ray paths. -/
theorem edgeFanPieceMap_sound {x y : EdgeFanPieces}
    (h : Relation.EqvGen EdgeFanSeam x y) : edgeFanPieceMap x = edgeFanPieceMap y := by
  induction h with
  | rel x y h =>
    cases h with
    | glue n t ht => exact edgeFanLinear_seam n t
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- Every plane coincidence is an actual cyclic-ray equivalence, including the common origin. -/
theorem edgeFanPieceMap_complete {x y : EdgeFanPieces}
    (h : edgeFanPieceMap x = edgeFanPieceMap y) : Relation.EqvGen EdgeFanSeam x y := by
  rcases x with ⟨n, x⟩
  rcases y with ⟨m, y⟩
  obtain h | h | h | h := edgeFanLinear_fiber n m x.val y.val x.property y.property h
  · obtain ⟨rfl, heq⟩ := h
    have heq' : x = y := Subtype.ext heq
    subst y
    exact Relation.EqvGen.refl _
  · obtain ⟨rfl, hx, hy, ht⟩ := h
    have heqx : x = ⟨![0, x.val 1], by intro k; fin_cases k <;> simp [x.property 1]⟩ := by
      apply Subtype.ext; funext k; fin_cases k <;> simp [hx]
    have heqy : y = ⟨![x.val 1, 0], by intro k; fin_cases k <;> simp [x.property 1]⟩ := by
      apply Subtype.ext; funext k; fin_cases k <;> simp [hy, ht]
    rw [heqx, heqy]
    exact Relation.EqvGen.rel _ _ (EdgeFanSeam.glue n (x.val 1) (x.property 1))
  · obtain ⟨rfl, hy, hx, ht⟩ := h
    have heqx : x = ⟨![y.val 1, 0], by intro k; fin_cases k <;> simp [y.property 1]⟩ := by
      apply Subtype.ext; funext k; fin_cases k <;> simp [hx, ht]
    have heqy : y = ⟨![0, y.val 1], by intro k; fin_cases k <;> simp [y.property 1]⟩ := by
      apply Subtype.ext; funext k; fin_cases k <;> simp [hy]
    rw [heqx, heqy]
    exact (Relation.EqvGen.rel _ _ (EdgeFanSeam.glue m (y.val 1) (y.property 1))).symm
  · obtain ⟨hx, hy⟩ := h
    have hx' : x = edgeOrthantZero := Subtype.ext hx
    have hy' : y = edgeOrthantZero := Subtype.ext hy
    rw [hx', hy']
    exact Relation.EqvGen.trans _ _ _ (edgeFanSeam_origin n) (edgeFanSeam_origin m).symm

/-- The prescribed six-ray gluing is precisely the actual plane kernel of the unfolding. -/
theorem edgeFanPieceMap_eqvGen_iff (x y : EdgeFanPieces) :
    Relation.EqvGen EdgeFanSeam x y ↔ edgeFanPieceMap x = edgeFanPieceMap y :=
  ⟨edgeFanPieceMap_sound, edgeFanPieceMap_complete⟩

/-- Every point of the coordinate plane lies in an actual unfolded nonnegative orthant. -/
theorem edgeFanPieceMap_surjective : Function.Surjective edgeFanPieceMap := by
  intro y
  have sector (n : Fin 6) (h : ∀ k, 0 ≤ edgeFanLinearInverse n y k) :
      ∃ x, edgeFanPieceMap x = y :=
    ⟨(n, ⟨edgeFanLinearInverse n y, h⟩), edgeFanLinear_right_inv n y⟩
  by_cases hx : 0 ≤ y 0
  · by_cases hy : 0 ≤ y 1
    · apply sector 0
      intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith
    · by_cases hs : 0 ≤ y 0 + y 1
      · apply sector 5
        intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith
      · apply sector 4
        intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith
  · by_cases hy : 0 ≤ y 1
    · by_cases hs : 0 ≤ y 0 + y 1
      · apply sector 1
        intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith
      · apply sector 2
        intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith
    · apply sector 3
      intro k; fin_cases k <;> norm_num [edgeFanLinearInverse, edgeFanRay] <;> linarith

end TauCeti.FigureEight
