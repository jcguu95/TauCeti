/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositivePLGluing

/-!
# Positive transitions from genuine original affine inverse covers

On every actual inverse cell, the quotient transition is the specified affine
map in precisely the original model coordinates. Strict determinant evidence
for those actual affine maps yields positive PL compatibility on the true
transition source. The statement retains every original representative and
chart source; it requires, rather than assumes away, determinant certificates.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Actual positive affine branches give positive PL quotient transitions on their true model
sources. -/
theorem isPositivePLOn_transition_of_affine_inverse_branches {ι : Type*} [Finite ι]
    (e e' : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hcover : Subtype.val '' e.target ⊆ ⋃ i, C i)
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (F : Bool → ((Fin 4 → ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)))
    (hforward : ∀ x : Pieces, Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source
      →
      (e' (Quotient.mk _ x)).val = F x.1 x.2.val.weights)
    (hpositive : ∀ i, 0 < nativeAffineDet ((F (B i)).comp (W i))) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ (e.symm.trans e') ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (e.symm.trans e').source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let s := I.symm ⁻¹' (e.symm.trans e').source ∩ range I
  refine isPositivePLOn_of_finite_polyhedral_cover C hC ?_ ?_
  · intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
      using I.right_inv hr.2
    exact hcover ⟨I.symm r, hq, hval⟩
  · intro i
    refine (isPositivePLOn_affine ((F (B i)).comp (W i)) (s ∩ C i) (hpositive i)).congr ?_
    intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1.1
    have hother : e.symm (I.symm r) ∈ e'.source := hr.1.1.2
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
      using I.right_inv hr.1.2
    have hc : (I.symm r).val ∈ C i := by rw [hval]; exact hr.2
    obtain ⟨x, hb, hw, hx⟩ := hbranch i (I.symm r) hq hc
    rw [hval] at hw
    have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by rw [hx];
      exact hother
    change I (e' (e.symm (I.symm r))) = F (B i) (W i r)
    dsimp only [I]
    rw [TauCeti.modelWithCornersHalfSpace_apply, ← hx, hforward x hs, hb, hw]

end TauCeti.FigureEight
