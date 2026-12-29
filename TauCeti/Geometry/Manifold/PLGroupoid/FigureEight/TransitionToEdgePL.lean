/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeForwardBranches

/-!
# Genuine transitions to the original six-sector edge chart

Intersect each original affine inverse branch with the target's closed original
high-endpoint cells. Within the actual transition source, those cells select the
unique physical edge sector of the same original quotient representative. The
actual chart value is therefore affine on every retained finite closed cell.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The original affine inverse branch restricted to a matching target edge sector. -/
def nativeEdgeTransitionCell {ι : Type*} (C : ι → Set ((ℝ × ℝ) × ℝ)) (B : ι → Bool)
    (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (c : Fin 2) (δ : ℝ) (i : ι) (n : Fin 6) :
    Set ((ℝ × ℝ) × ℝ) := C i ∩ if (edgeCycleState c n).1 = B i then
      {r | δ ≤ W i r ((edgeCycleState c n).2 0) ∧ δ ≤ W i r ((edgeCycleState c n).2 1)} else ∅

/-- Every matching original inverse/target sector cell is a genuine convex polyhedron. -/
theorem isConvexPolyhedron_nativeEdgeTransitionCell {ι : Type*}
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (B : ι → Bool)
    (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (c : Fin 2) (δ : ℝ) (i : ι) (n : Fin 6) :
    TauCeti.IsConvexPolyhedron (nativeEdgeTransitionCell C B W c δ i n) := by
  apply (hC i).inter
  by_cases h : (edgeCycleState c n).1 = B i
  · simp only [ite_eq_left h]
    exact (TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ _ δ)
      ((ContinuousLinearMap.proj ((edgeCycleState c n).2 0) : (Fin 4 → ℝ) →L[ℝ]
        ℝ).toContinuousAffineMap.comp (W i))).inter
      (TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ _ δ)
        ((ContinuousLinearMap.proj ((edgeCycleState c n).2 1) : (Fin 4 → ℝ) →L[ℝ]
          ℝ).toContinuousAffineMap.comp (W i)))
  · simp only [ite_eq_right h]
    have he := TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ ((ℝ × ℝ) × ℝ) (1 :
      ℝ))
    change TauCeti.IsConvexPolyhedron {_ : ((ℝ × ℝ) × ℝ) | (1 : ℝ) ≤ 0} at he
    have heq : {_ : ((ℝ × ℝ) × ℝ) | (1 : ℝ) ≤ 0} = ∅ := by ext; norm_num
    rw [heq] at he
    exact he

/-- A genuine affine inverse cover intersects the matching original edge sectors in a cover
of the actual transition source. -/
theorem nativeEdgeTransitionCell_cover_of_inverse_branches {ι : Type*}
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ))
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r)
    (hcover : Subtype.val '' e.target ⊆ ⋃ i, C i) :
    (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
      (e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p))).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)) ⊆
      ⋃ k : ι × Fin 6, nativeEdgeTransitionCell C B W c δ k.1 k.2 := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := nativeInteriorChart (.edge c δ l r hl hr p)
  intro v hv
  have hq : I.symm v ∈ e.target := hv.1.1
  have hother : e.symm (I.symm v) ∈ e'.source := hv.1.2
  have hval : (I.symm v).val = v := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
    using I.right_inv hv.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨I.symm v, hq, hval⟩)
  obtain ⟨x, hb, hw, hx⟩ := hbranch i (I.symm v) hq (by rw [hval]; exact hi)
  rw [hval] at hw
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by rw [hx];
    exact hother
  obtain ⟨z, hz⟩ := nativeEdgeChart_source_original c δ l r hl hr p x hs
  have htag : (edgeCycleState c z.1).1 = B i := by rw [← hb, hz]; rfl
  refine mem_iUnion.mpr ⟨(i, z.1), hi, ?_⟩
  simp only [ite_eq_left htag]
  change δ ≤ W i v ((edgeCycleState c z.1).2 0) ∧ δ ≤ W i v ((edgeCycleState c z.1).2 1)
  rw [← hw, hz]
  exact ⟨(edgeCycleState_closedHighVertices c z.1 δ l r z.2 _).mpr (by simp),
    (edgeCycleState_closedHighVertices c z.1 δ l r z.2 _).mpr (by simp)⟩

/-- Each matching original inverse/edge cell has the same affine actual quotient-transition
formula. -/
theorem nativeEdgeTransition_affine_of_inverse_branch {ι : Type*}
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ))
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r)
    (i : ι) (n : Fin 6) (v : (ℝ × ℝ) × ℝ)
    (hv : v ∈ ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
      (e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p))).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ∩
          nativeEdgeTransitionCell C B W c δ i n) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
      ((e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p)))
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm v)) =
        (planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp
          (W i))) v := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := nativeInteriorChart (.edge c δ l r hl hr p)
  let A := planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp
    (W i))
  have hq : I.symm v ∈ e.target := hv.1.1.1
  have hother : e.symm (I.symm v) ∈ e'.source := hv.1.1.2
  have hval : (I.symm v).val = v := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
    using I.right_inv hv.1.2
  have htag : (edgeCycleState c n).1 = B i := by
    by_contra h
    have hempty := hv.2.2
    change v ∈ (if (edgeCycleState c n).1 = B i then _ else ∅) at hempty
    rw [ite_eq_right h] at hempty
    exact hempty
  have hweights := hv.2.2
  change v ∈ (if (edgeCycleState c n).1 = B i then _ else ∅) at hweights
  rw [ite_eq_left htag] at hweights
  obtain ⟨x, hb, hw, hx⟩ := hbranch i (I.symm v) hq (by rw [hval]; exact hv.2.1)
  rw [hval] at hw
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by rw [hx];
    exact hother
  have hc : (x.2.val.weights : Fin 4 → ℝ) ∈ nativeEdgeForwardCell c n δ := by rw [hw]; exact
    hweights
  change I (e' (e.symm (I.symm v))) = A v
  dsimp only [I]
  rw [TauCeti.modelWithCornersHalfSpace_apply, ← hx,
    nativeEdgeChart_source_forward_branch c δ l r hl hr p x hs n (htag.trans hb.symm) hc, hw]
  rfl

/-- Actual quotient transitions to an original edge chart are PL from any genuine finite affine
inverse cover. -/
theorem isPLOn_transition_to_edge_of_affine_inverse_branches {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hcover : Subtype.val '' e.target ⊆ ⋃ i, C i)
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ (e.symm.trans (nativeInteriorChart (.edge c δ l r
        hl hr p))) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
        (e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p))).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := nativeInteriorChart (.edge c δ l r hl hr p)
  let s := I.symm ⁻¹' (e.symm.trans e').source ∩ range I
  let D : (ι × Fin 6) → Set ((ℝ × ℝ) × ℝ) := fun k => nativeEdgeTransitionCell C B W c δ k.1 k.2
  refine isPLOn_of_finite_polyhedral_cover D (fun k => isConvexPolyhedron_nativeEdgeTransitionCell C
    hC B W c δ k.1 k.2) ?_ ?_
  · exact nativeEdgeTransitionCell_cover_of_inverse_branches
      e C B W hbranch c δ l r hl hr p hcover
  · rintro ⟨i, n⟩
    let A := planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp
      (W i))
    refine (TauCeti.isPLOn_continuousAffineMap A (s ∩ D (i, n))).congr ?_
    intro v hv
    exact nativeEdgeTransition_affine_of_inverse_branch e C B W hbranch c δ l r hl hr p i n v hv

end TauCeti.FigureEight
