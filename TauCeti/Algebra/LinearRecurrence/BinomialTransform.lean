/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial

/-!
# Binomial transforms and translated shift eigenvalues

The shift is the existing `LinearMap.funLeft R R Nat.succ`; its difference at `a` is
`LinearMap.funLeft R R Nat.succ - a • 1`. The binomial transform with parameter `c`
intertwines differences at `a` and `c + a`. It is invertible, with inverse parameter `-c`,
and transports the actual generalized eigenspaces, including the maximal one.

Miyamoto's polynomial obstruction is Lemma 13, equation (4.2), of M. Miyamoto,
*C₂-cofiniteness of cyclic-orbifold models*, arXiv:1306.5031, §4. The proof here uses
generalized shift eigenspaces instead of eventual positivity, and proves no VOA identity.
See `TauCeti.Algebra.LinearRecurrence.ExponentialPolynomial` for the surrounding uniqueness
theory. The transform and its shift identity work over commutative semirings; its inverse
and eigenvalue transport work over arbitrary commutative rings. The polynomial obstruction
only needs a characteristic-zero domain. Injectivity only requires cancellative addition.

Adapted and generalized from `VOA/Classification/COne/OrbC2Binomial.lean` in
Fedor-Popov/Lean_VOA, original commit faedf8eb9e3fe275d3ac09e645aac694e496e965,
blob eee194001d0730bdb26307f9efd9690c0cbed013. Thanks to Fedor K. Popov and
Leonardo Rastelli for the source mathematics. This adaptation was aided by Muse Spark,
Codex, and Claude.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The binomial transform of a sequence: its coefficient of `f (n - j)` is
`n.choose j * c ^ j`. -/
def binomialTransform (c : R) : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun f n := ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * c ^ j * f (n - j)
  map_add' f g := by ext n; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The zeroth coefficient of the binomial transform is unchanged. -/
@[simp] theorem binomialTransform_apply_zero (c : R) (f : ℕ → R) :
    binomialTransform c f 0 = f 0 := by simp [binomialTransform]

/-- Pascal's rule intertwines the binomial transform with the forward shift. -/
theorem binomialTransform_shift (c : R) (f : ℕ → R) :
    LinearMap.funLeft R R Nat.succ (binomialTransform c f) =
      binomialTransform c (LinearMap.funLeft R R Nat.succ f) + c • binomialTransform c f := by
  ext n
  change (∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : R) *
    c ^ j * f (n + 1 - j)) = _
  simp_rw [mul_assoc]
  rw [Finset.sum_choose_succ_mul (fun i j => c ^ i * f j)]
  change _ = (∑ j ∈ Finset.range (n + 1), _) + c * ∑ j ∈ Finset.range (n + 1), _
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.mp hj; omega]
    simp only [LinearMap.funLeft_apply, mul_assoc]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

/-- The binomial transform is triangular with diagonal entries one, hence injective whenever
addition is cancellative. -/
theorem binomialTransform_injective [IsLeftCancelAdd R] (c : R) :
    Function.Injective (binomialTransform c) := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrFun h n
    change (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * c ^ j * f (n - j)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * c ^ j * g (n - j) at hn
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hn
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at hn
    have hr : (∑ j ∈ Finset.range n, (n.choose (j + 1) : R) * c ^ (j + 1) *
        f (n - (j + 1))) =
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : R) * c ^ (j + 1) * g (n - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (n - (j + 1)) (by have := Finset.mem_range.mp hj; omega)]
    rw [hr] at hn
    exact add_left_cancel hn

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

local notation "S" => LinearMap.funLeft R R Nat.succ
local notation "D" => fun a : R ↦ S - a • (1 : Module.End R (ℕ → R))

/-- The binomial transform translates the eigenvalue of a shift difference by `c`. -/
theorem binomialTransform_difference (c a : R) (f : ℕ → R) :
    D (c + a) (binomialTransform c f) = binomialTransform c (D a f) := by
  rw [LinearMap.sub_apply, binomialTransform_shift]
  change _ = binomialTransform c (S f - a • f)
  rw [map_sub, map_smul]
  ext n
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, one_apply_eq_self]
  ring

/-- The intertwining identity holds for every power of the shift difference. -/
theorem binomialTransform_difference_pow (c a : R) (k : ℕ) (f : ℕ → R) :
    (D (c + a) ^ k) (binomialTransform c f) = binomialTransform c ((D a ^ k) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, binomialTransform_difference,
      pow_succ', mul_apply_eq_comp]

/-- Applying the transform with parameter `-c` undoes the transform with parameter `c`. -/
@[simp] theorem binomialTransform_neg_apply (c : R) (f : ℕ → R) :
    binomialTransform (-c) (binomialTransform c f) = f := by
  have hcomm (g : ℕ → R) :
      S (binomialTransform (-c) (binomialTransform c g)) =
        binomialTransform (-c) (binomialTransform c (S g)) := by
    rw [binomialTransform_shift, binomialTransform_shift, map_add, map_smul]
    ext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  ext n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    change S (binomialTransform (-c) (binomialTransform c f)) n = S f n
    rw [hcomm]
    exact ih (S f)

/-- Applying the transform with parameter `c` undoes the transform with parameter `-c`. -/
@[simp] theorem binomialTransform_apply_neg (c : R) (f : ℕ → R) :
    binomialTransform c (binomialTransform (-c) f) = f := by
  simpa only [neg_neg] using binomialTransform_neg_apply (-c) f

/-- The binomial transform is an automorphism of the module of sequences. -/
def binomialTransformEquiv (c : R) : (ℕ → R) ≃ₗ[R] (ℕ → R) :=
  LinearEquiv.ofLinearMap (binomialTransform c) (binomialTransform (-c))
    (LinearMap.ext fun f ↦ binomialTransform_apply_neg c f)
    (LinearMap.ext fun f ↦ binomialTransform_neg_apply c f)

/-- The transform preserves and reflects generalized shift eigenspaces, with translated
eigenvalue and unchanged exponent, including exponent `∞`. -/
theorem binomialTransform_mem_genEigenspace_iff (c a : R) (k : ℕ∞) (f : ℕ → R) :
    binomialTransform c f ∈ Module.End.genEigenspace S (c + a) k ↔
      f ∈ Module.End.genEigenspace S a k := by
  simp only [Module.End.mem_genEigenspace, LinearMap.mem_ker]
  constructor
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, binomialTransform_injective c ?_⟩
    rw [← binomialTransform_difference_pow, h, map_zero]
  · rintro ⟨l, hl, h⟩
    exact ⟨l, hl, by rw [binomialTransform_difference_pow, h, map_zero]⟩

/-- The image of the actual generalized eigenspace at `a` is exactly the generalized
eigenspace at `c + a`; this includes the maximal generalized eigenspace. -/
theorem map_genEigenspace_binomialTransform (c a : R) (k : ℕ∞) :
    (Module.End.genEigenspace S a k).map (binomialTransform c) =
      Module.End.genEigenspace S (c + a) k := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (binomialTransform_mem_genEigenspace_iff c a k g).mpr hg
  · intro hf
    refine ⟨binomialTransform (-c) f, ?_, binomialTransform_apply_neg c f⟩
    apply (binomialTransform_mem_genEigenspace_iff c a k _).mp
    simpa only [binomialTransform_apply_neg] using hf

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

local notation "S" => LinearMap.funLeft R R Nat.succ
local notation "D" => fun a : R ↦ S - a • (1 : Module.End R (ℕ → R))

/-- Miyamoto's Lemma 13, equation (4.2), in arXiv:1306.5031: distinct generalized shift
eigenvalues rule out a nonzero polynomial pair. The exact excluded parameter is `c = -2`. -/
theorem miyamoto_polynomial_obstruction (c : R) (hc : c + 1 ≠ -1) (P Q : Polynomial R)
    (h : ∀ n : ℕ, binomialTransform c (fun j : ℕ ↦ P.eval (j : R)) n =
      (-1 : R) ^ n * Q.eval (n : R)) : P = 0 ∧ Q = 0 := by
  have he : binomialTransform c (fun n : ℕ ↦ P.eval (n : R)) =
      (fun n : ℕ ↦ (-1 : R) ^ n * Q.eval (n : R)) := funext h
  have hrestrict : (fun g : R → R ↦ fun n : ℕ ↦ g (n : R)).Semiconj
      (fwdDiff (1 : R)) (D 1) := by
    intro g
    ext n
    simp [fwdDiff, LinearMap.funLeft_apply, Nat.cast_succ]
  have hnil : (D 1 ^ (P.natDegree + 1)) (fun n : ℕ ↦ P.eval (n : R)) = 0 := by
    rw [pow_apply_eq_iterate]
    simpa only [Polynomial.fwdDiff_iter_degree_add_one_eq_zero, Pi.zero_apply, Pi.zero_def] using
      (hrestrict.iterate_right (P.natDegree + 1) P.eval).symm
  have hP : binomialTransform c (fun n : ℕ ↦ P.eval (n : R)) ∈
      Module.End.genEigenspace S (c + 1) (P.natDegree + 1 : ℕ) := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
      binomialTransform_difference_pow, hnil, map_zero]
  have hQ : binomialTransform c (fun n : ℕ ↦ P.eval (n : R)) ∈
      Module.End.genEigenspace S (-1) (Q.natDegree + 1 : ℕ) := by
    rw [he]
    simpa only [mul_comm] using Q.eval_mul_pow_mem_genEigenspace (-1 : R)
      (Q.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self Q.natDegree))
  have hz := (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace S hc
    (P.natDegree + 1 : ℕ) (Q.natDegree + 1 : ℕ))) _ hP hQ
  have hp : (fun n : ℕ ↦ P.eval (n : R)) = 0 :=
    binomialTransform_injective c (hz.trans (map_zero (binomialTransform c)).symm)
  have eval_zero (A : Polynomial R) (ha : ∀ n : ℕ, A.eval (n : R) = 0) : A = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := R))).mono
    rintro _ ⟨n, rfl⟩
    simpa using ha n
  refine ⟨eval_zero P (congrFun hp), eval_zero Q fun n ↦ ?_⟩
  have hq := congrFun (he.symm.trans hz) n
  exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The integral cyclic orders `p ≥ 2` in Miyamoto's equation satisfy its exact parameter
condition; in fact every nonzero integral order does. The cast of `p - 2` is a ring subtraction,
not truncated natural subtraction. -/
theorem miyamoto_polynomial_obstruction_order (p : ℤ) (hp : p ≠ 0) (P Q : Polynomial R)
    (h : ∀ n : ℕ, binomialTransform ((p : R) - 2) (fun j : ℕ ↦ P.eval (j : R)) n =
      (-1 : R) ^ n * Q.eval (n : R)) : P = 0 ∧ Q = 0 := by
  apply miyamoto_polynomial_obstruction ((p : R) - 2) _ P Q h
  intro he
  have hz : (p : R) = 0 := by linear_combination he
  have hz' : p = 0 := by exact_mod_cast hz
  exact hp hz'

end Domain

end TauCeti
