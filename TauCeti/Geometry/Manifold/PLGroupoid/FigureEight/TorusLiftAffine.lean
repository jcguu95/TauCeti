/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusLift
public import TauCeti.Topology.PL.Map

/-!
# Actual affine local lifts of the original periodic plane

Near each original developed point in a genuine torus rectangle, the actual
lift is one fixed integer translation. The proof retains the original periods
one and four and uses the actual quotient chart inverse, rather than assuming
that the integer shift is locally constant.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- Projection of the original periodic coordinate plane to the same native torus. -/
def nativeTorusProjection (x : ℝ × ℝ) : BoundaryTorus :=
  ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ)))

/-- The actual inverse quotient chart sends a developed plane point to its original torus
projection. -/
theorem torusLocalChart_symm_apply (a b : ℝ) (x : ℝ × ℝ) :
    (torusLocalChart a b).symm x = nativeTorusProjection x := rfl

/-- The genuine affine translation by the original unit and four-unit periods. -/
def torusPeriodAffine (n m : ℤ) : (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ ((n : ℝ), 4 * (m : ℝ))

/-- The native integer affine translation has exactly the two original period formulas. -/
theorem torusPeriodAffine_apply (n m : ℤ) (x : ℝ × ℝ) :
    torusPeriodAffine n m x = (x.1 + n, x.2 + 4 * m) := rfl

/-- The actual native plane projection is unchanged by an original lattice-period translation. -/
theorem nativeTorusProjection_period (n m : ℤ) (x : ℝ × ℝ) :
    nativeTorusProjection (torusPeriodAffine n m x) = nativeTorusProjection x := by
  apply Prod.ext
  · change ((x.1 + (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add]
    have hn : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩
    rw [hn, add_zero]
    rfl
  · change ((x.2 + 4 * (m : ℝ) : ℝ) : AddCircle (4 : ℝ)) = _
    rw [AddCircle.coe_add]
    have hm : ((4 * (m : ℝ) : ℝ) : AddCircle (4 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (4 : ℝ)).mpr ⟨m, by simp [zsmul_eq_mul, mul_comm]⟩
    rw [hm, add_zero]
    rfl

/-- On the actual translated rectangle the original torus lift is precisely one affine period shift.
-/
theorem torusLocalChart_eq_period (a b : ℝ) (n m : ℤ) (x : ℝ × ℝ)
    (hx : torusPeriodAffine n m x ∈ (torusLocalChart a b).target) :
    torusLocalChart a b (nativeTorusProjection x) = torusPeriodAffine n m x := by
  have he := (torusLocalChart a b).right_inv hx
  rw [torusLocalChart_symm_apply, nativeTorusProjection_period] at he
  exact he

/-- Each actual developed point in a native rectangle has a neighborhood with one fixed original
affine lift. -/
theorem torusLocalChart_local_affine (a b : ℝ) (x : ℝ × ℝ)
    (hx : nativeTorusProjection x ∈ (torusLocalChart a b).source) :
    ∃ n m : ℤ, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ x ∈ U ∧
      EqOn (fun y => torusLocalChart a b (nativeTorusProjection y)) (torusPeriodAffine n m) U := by
  obtain ⟨n, m, hn, hm⟩ := torusLocalChart_period_shift a b x hx
  have he : torusLocalChart a b (nativeTorusProjection x) = torusPeriodAffine n m x :=
    Prod.ext hn hm
  let U := torusPeriodAffine n m ⁻¹' (torusLocalChart a b).target
  refine ⟨n, m, U, (torusLocalChart a b).open_target.preimage (torusPeriodAffine n m).continuous,
    ?_, ?_⟩
  · change torusPeriodAffine n m x ∈ (torusLocalChart a b).target
    rw [← he]
    exact (torusLocalChart a b).map_source hx
  · intro y hy
    exact torusLocalChart_eq_period a b n m y hy

/-- The actual native rectangle lift is PL on its true original periodic-plane source. -/
theorem isPLOn_torusLocalChart_lift (a b : ℝ) :
    TauCeti.IsPLOn (fun x => torusLocalChart a b (nativeTorusProjection x))
      (nativeTorusProjection ⁻¹' (torusLocalChart a b).source) := by
  rw [TauCeti.isPLOn_iff]
  intro x hx
  obtain ⟨n, m, U, hU, hxU, he⟩ := torusLocalChart_local_affine a b x hx
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), ?_⟩
  exact (TauCeti.isPiecewiseAffineOn_continuousAffineMap (torusPeriodAffine n m) U).congr he

end TauCeti.FigureEight
