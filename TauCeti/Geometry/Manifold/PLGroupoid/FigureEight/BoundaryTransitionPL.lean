/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.WeightMaxCells

/-!
# PL transitions between actual native boundary charts

The original inverse-weight polyhedra cover the true transition source in
real model coordinates. Each inverse branch reconstructs the same quotient
point; the second original chart therefore uses its genuine PL sector formula
on the recovered affine weights. Finite polyhedral gluing proves the actual
model transition PL.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual transition between two of the four original native boundary charts. -/
def nativeBoundaryTransition (a d a' d' : Bool) : OpenPartialHomeomorph NativeHalfSpace
    NativeHalfSpace :=
  (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm.trans
    (coreBoundaryChart (torusHorizontalCut a') (torusVerticalCut d'))

/-- One genuine affine inverse representative determines the exact original boundary formula. -/
private theorem nativeBoundaryTransition_affine_value
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace) (b : Bool)
    (W : (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (a d : Bool) (i : Fin 4)
    (r : (ℝ × ℝ) × ℝ)
    (hr : r ∈ (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
      (e.symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))).source ∩
      range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)))
    (x : Pieces) (hb : x.1 = b) (hw : (x.2.val.weights : Fin 4 → ℝ) = W r)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x =
      e.symm ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm r))
    (hm : ∀ k, W r k ≤ W r i) :
    W r ∈ boundarySectorSource b i (torusHorizontalCut a) (torusVerticalCut d) ∧
      TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
        ((e.symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)))
          ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm r)) =
        boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut d) (W r) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
      CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d) := by
    rw [← coreBoundaryChart_source, hx]
    exact hr.1.2
  have hm' : ∀ k, x.2.val.weights k ≤ x.2.val.weights i := by
    intro k
    rw [hw]
    exact hm k
  obtain ⟨hws, hformula⟩ := coreBoundaryChart_source_maximum
    (torusHorizontalCut a) (torusVerticalCut d) x i hs hm'
  change (x.2.val.weights : Fin 4 → ℝ) ∈
    boundarySectorSource x.1 i (torusHorizontalCut a) (torusVerticalCut d) at hws
  rw [hw, hb] at hws
  refine ⟨hws, ?_⟩
  rw [TauCeti.modelWithCornersHalfSpace_apply]
  change (e' (e.symm (I.symm r))).val = _
  rw [← hx, hformula, hw, hb]

/-- Any genuine finite affine inverse cover gives a PL transition to the same original boundary
chart. -/
theorem isPLOn_transition_to_boundary_of_affine_inverse_branches {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ k, TauCeti.IsConvexPolyhedron (C k))
    (hcover : ∀ q : NativeHalfSpace, q ∈ e.target → q.val ∈ ⋃ k, C k)
    (B : ι → Bool) (A : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ k q, q ∈ e.target → q.val ∈ C k → ∃ x : Pieces,
      x.1 = B k ∧ (x.2.val.weights : Fin 4 → ℝ) = A k q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (a d : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘
        (e.symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
        (e.symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let s := I.symm ⁻¹' ((e.symm.trans e')).source ∩ range I
  let D : (ι × Fin 4) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    C k.1 ∩ nativeWeightMaxCell (A k.1) k.2
  refine isPLOn_of_finite_polyhedral_cover D (fun k =>
    (hC k.1).inter
      (isConvexPolyhedron_nativeWeightMaxCell (A k.1) k.2)) ?_ ?_
  · intro r hr
    have hval : (I.symm r).val = r := by
      simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.2
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover (I.symm r) hr.1.1)
    rw [hval] at hk
    obtain ⟨i, hi⟩ := mem_iUnion.mp (nativeWeightMaxCell_cover (A k) r)
    exact mem_iUnion.mpr ⟨(k, i), hk, hi⟩
  · intro k
    obtain ⟨k, i⟩ := k
    let W := A k
    let b := B k
    have key (r : (ℝ × ℝ) × ℝ) (hr : r ∈ s ∩ D (k, i)) :
        W r ∈ boundarySectorSource b i (torusHorizontalCut a) (torusVerticalCut d) ∧
        I ((e.symm.trans e') (I.symm r)) = boundarySectorCoordinates b i (torusHorizontalCut a)
          (torusVerticalCut d) (W r) := by
      have hq : I.symm r ∈ e.target := hr.1.1.1
      have hval : (I.symm r).val = r := by
        simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.1.2
      have hc : (I.symm r).val ∈ C k := by rw [hval]; exact hr.2.1
      obtain ⟨x, hb, hw, hx⟩ := hbranch k (I.symm r) hq hc
      rw [hval] at hw
      exact nativeBoundaryTransition_affine_value e b W a d i r hr.1 x hb hw hx hr.2.2
    have hPL := (isPLOn_boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut
      d)).comp
      (TauCeti.isPLOn_continuousAffineMap W (s ∩ D (k, i))) (fun r hr => (key r hr).1)
    exact hPL.congr (fun r hr => (key r hr).2)

/-- Every actual native boundary-to-boundary transition is PL in the genuine dimension-three
half-space model. -/
theorem isPLOn_nativeBoundaryTransition (a d a' d' : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBoundaryTransition a d a' d' ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBoundaryTransition a d a'
        d').source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let C : (Bool × Fin 4 × Bool × Bool) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2
  let W : (Bool × Fin 4 × Bool × Bool) →
      (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)) := fun k =>
    boundarySectorWeightsAffine k.1 k.2.1 (nativeBoundaryPeriod k.2.2.1)
      (nativeBoundaryPeriod k.2.2.2)
  apply isPLOn_transition_to_boundary_of_affine_inverse_branches
    (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)) C
    (fun k => isConvexPolyhedron_boundaryInverseCell _ _ _ _) ?_ Prod.fst W ?_ a' d'
  · intro q hq
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d q hq
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩
  · rintro ⟨b, i, n, m⟩ q hq hc
    exact ⟨boundaryInversePiece b i n m ⟨q.val, hc⟩, rfl, rfl,
      (coreBoundaryChart_inverse_branch a d b i n m q hq hc).symm⟩

end TauCeti.FigureEight
