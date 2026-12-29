/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.WeightMaxCells

/-!
# Genuine native body/face-to-boundary PL transitions

The original finite inverse and maximum-weight polyhedra give the true high vertex on the
actual transition source. The original affine inverse weights therefore
feed the genuine PL boundary-sector formula at the same quotient point.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an original native body or inherited-face chart to a boundary rectangle. -/
def nativeSimpleToBoundary (j : NativeSimpleIndex) (a d : Bool) : OpenPartialHomeomorph NativeHalfSpace NativeHalfSpace :=
  (nativeSimpleChart j).symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))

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

/-- Any genuine finite affine inverse cover gives a PL transition to the same original boundary chart. -/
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
        I ((e.symm.trans e') (I.symm r)) = boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut d) (W r) := by
      have hq : I.symm r ∈ e.target := hr.1.1.1
      have hval : (I.symm r).val = r := by
        simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.1.2
      have hc : (I.symm r).val ∈ C k := by rw [hval]; exact hr.2.1
      obtain ⟨x, hb, hw, hx⟩ := hbranch k (I.symm r) hq hc
      rw [hval] at hw
      exact nativeBoundaryTransition_affine_value e b W a d i r hr.1 x hb hw hx hr.2.2
    have hPL := (isPLOn_boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut d)).comp
      (TauCeti.isPLOn_continuousAffineMap W (s ∩ D (k, i))) (fun r hr => (key r hr).1)
    exact hPL.congr (fun r hr => (key r hr).2)

/-- Every actual native body/face-to-boundary transition is PL on its genuine real model source. -/
theorem isPLOn_nativeSimpleToBoundary (j : NativeSimpleIndex) (a d : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeSimpleToBoundary j a d ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeSimpleToBoundary j a d).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  exact isPLOn_transition_to_boundary_of_affine_inverse_branches (nativeSimpleChart j)
    (nativeSimpleCell j) (isConvexPolyhedron_nativeSimpleCell j)
    (fun q _ => nativeSimpleCell_cover j q.val) (nativeSimpleBranchBool j)
    (nativeSimpleWeights j) (nativeSimpleChart_inverse_branch j) a d

end TauCeti.FigureEight
