/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OrientationBranches

/-!
# Positive piecewise affine decompositions in the actual native model

Each finite affine decomposition records the strictly positive determinant of
its actual affine maps, including the maps used on closed cells at seams.
Local positive decompositions imply the existing PL predicate. These predicates
alone do not assert that the original quotient chart transitions satisfy them.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- A genuine finite polyhedral affine decomposition whose every map preserves orientation. -/
def IsPositivePiecewiseAffineOn (f : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ))
    (s : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  ∃ n : ℕ, ∃ C : Fin n → Set ((ℝ × ℝ) × ℝ),
    ∃ A : Fin n → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)),
      (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧ s ⊆ ⋃ i, C i ∧
      (∀ i, EqOn f (A i) (s ∩ C i)) ∧ ∀ i, 0 < nativeAffineDet (A i)

/-- Positive finite affine decompositions locally on the true coordinate source. -/
def IsPositivePLOn (f : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ))
    (s : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, IsPositivePiecewiseAffineOn f U

/-- Forgetting determinant certificates retains the actual upstream piecewise-affine predicate. -/
theorem IsPositivePiecewiseAffineOn.isPiecewiseAffineOn {f s}
    (hf : IsPositivePiecewiseAffineOn f s) : TauCeti.IsPiecewiseAffineOn f s := by
  obtain ⟨n, C, A, hC, hcov, he, _⟩ := hf
  exact TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n) (C := C) (A := A) hC hcov he

/-- Positive PL maps satisfy the actual upstream PL predicate on precisely the same source. -/
theorem IsPositivePLOn.isPLOn {f s} (hf : IsPositivePLOn f s) : TauCeti.IsPLOn f s := by
  rw [TauCeti.isPLOn_iff]
  intro x hx
  obtain ⟨U, hU, hp⟩ := hf x hx
  exact ⟨U, hU, hp.isPiecewiseAffineOn⟩

/-- Restriction preserves every original positive affine piece. -/
theorem IsPositivePiecewiseAffineOn.mono {f s t} (hf : IsPositivePiecewiseAffineOn f s)
    (ht : t ⊆ s) : IsPositivePiecewiseAffineOn f t := by
  obtain ⟨n, C, A, hC, hcov, he, hpos⟩ := hf
  exact ⟨n, C, A, hC, fun x hx => hcov (ht hx),
    fun i x hx => he i ⟨ht hx.1, hx.2⟩, hpos⟩

/-- Agreement on the actual source preserves every positive affine certificate. -/
theorem IsPositivePiecewiseAffineOn.congr {f g s} (hf : IsPositivePiecewiseAffineOn f s)
    (hfg : EqOn g f s) : IsPositivePiecewiseAffineOn g s := by
  obtain ⟨n, C, A, hC, hcov, he, hpos⟩ := hf
  exact ⟨n, C, A, hC, hcov, fun i x hx => (hfg hx.1).trans (he i hx), hpos⟩

/-- A true positive affine map supplies a one-piece decomposition on any source. -/
theorem isPositivePiecewiseAffineOn_affine
    (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) (s : Set ((ℝ × ℝ) × ℝ))
    (hA : 0 < nativeAffineDet A) : IsPositivePiecewiseAffineOn A s := by
  refine ⟨1, fun _ => univ, fun _ => A, fun _ => TauCeti.isConvexPolyhedron_univ,
    ?_, fun _ _ _ => rfl, fun _ => hA⟩
  intro x _
  exact mem_iUnion.mpr ⟨0, mem_univ x⟩

/-- Every original adjusted affine branch transition has an actual positive finite decomposition. -/
theorem isPositivePiecewiseAffineOn_original_transition (i j : NativeOrientationBranch)
    (s : Set ((ℝ × ℝ) × ℝ)) :
    IsPositivePiecewiseAffineOn ((nativeOrientationForward j).comp (nativeOrientationInverse i)) s
      :=
  isPositivePiecewiseAffineOn_affine _ s (nativeOrientationTransition_det_pos i j)

end TauCeti.FigureEight
