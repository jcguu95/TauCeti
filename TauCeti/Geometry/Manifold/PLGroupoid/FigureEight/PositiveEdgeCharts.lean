/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveSimpleCharts

/-!
# Positive actual transitions to original six-sector edge charts

Intersect genuine inverse cells with the actual target high-endpoint cells.
The true quotient source selects the original physical edge sector. The exact
certified inverse coordinates prove positivity of every actual affine piece.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Actual quotient transitions to an original edge chart are PL from any genuine finite affine inverse cover. -/
theorem isPositivePLOn_transition_to_edge_of_affine_inverse_branches {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hcover : Subtype.val '' e.target ⊆ ⋃ i, C i)
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r)
    (hpositive : ∀ i n, 0 < nativeAffineDet (planeModelAffineMap.comp
      ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp (W i)))) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ (e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p))) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
        (e.symm.trans (nativeInteriorChart (.edge c δ l r hl hr p))).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e' := nativeInteriorChart (.edge c δ l r hl hr p)
  let s := I.symm ⁻¹' (e.symm.trans e').source ∩ range I
  let D : (ι × Fin 6) → Set ((ℝ × ℝ) × ℝ) := fun k => nativeEdgeTransitionCell C B W c δ k.1 k.2
  refine isPositivePLOn_of_finite_polyhedral_cover D (fun k => isConvexPolyhedron_nativeEdgeTransitionCell C hC B W c δ k.1 k.2) ?_ ?_
  · intro v hv
    have hq : I.symm v ∈ e.target := hv.1.1
    have hother : e.symm (I.symm v) ∈ e'.source := hv.1.2
    have hval : (I.symm v).val = v := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hv.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ⟨I.symm v, hq, hval⟩)
    obtain ⟨x, hb, hw, hx⟩ := hbranch i (I.symm v) hq (by rw [hval]; exact hi)
    rw [hval] at hw
    have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by rw [hx]; exact hother
    obtain ⟨z, hz⟩ := nativeEdgeChart_source_original c δ l r hl hr p x hs
    have htag : (edgeCycleState c z.1).1 = B i := by rw [← hb, hz]; rfl
    refine mem_iUnion.mpr ⟨(i, z.1), hi, ?_⟩
    simp only [ite_eq_left htag]
    change δ ≤ W i v ((edgeCycleState c z.1).2 0) ∧ δ ≤ W i v ((edgeCycleState c z.1).2 1)
    rw [← hw, hz]
    exact ⟨(edgeCycleState_closedHighVertices c z.1 δ l r z.2 _).mpr (by simp),
      (edgeCycleState_closedHighVertices c z.1 δ l r z.2 _).mpr (by simp)⟩
  · intro k
    obtain ⟨i, n⟩ := k
    let A := planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp (W i))
    refine (isPositivePLOn_affine A (s ∩ D (i, n)) (hpositive i n)).congr ?_
    intro v hv
    have hq : I.symm v ∈ e.target := hv.1.1.1
    have hother : e.symm (I.symm v) ∈ e'.source := hv.1.1.2
    have hval : (I.symm v).val = v := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hv.1.2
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
    have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by rw [hx]; exact hother
    have hc : (x.2.val.weights : Fin 4 → ℝ) ∈ nativeEdgeForwardCell c n δ := by rw [hw]; exact hweights
    change I (e' (e.symm (I.symm v))) = A v
    dsimp only [I]
    rw [TauCeti.modelWithCornersHalfSpace_apply, ← hx,
      nativeEdgeChart_source_forward_branch c δ l r hl hr p x hs n (htag.trans hb.symm) hc, hw]
    rfl

/-- Edge chart adjustment is the identity on the exact original partial chart. -/
theorem nativeOrientedChart_edge (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r) :
    nativeOrientedChart (.inl (.edge c δ l r hl hr p)) =
      nativeInteriorChart (.edge c δ l r hl hr p) := by
  simp [nativeOrientedChart, nativeChart, nativeOrientationHomeomorph]

/-- The actual edge transition affine map is the certified original affine branch transition. -/
theorem nativeEdgeForward_comp_oriented_inverse (i : NativeChartIndex) (k : NativeOriginalBranch i)
    (c : Fin 2) (n : Fin 6) :
    planeModelAffineMap.comp ((nativeSectorCoordinatesCLM c n).toContinuousAffineMap.comp (nativeOrientedWeights i k)) =
      (originalSectorAffine c n).comp (nativeOrientationInverse (nativeOriginalOrientationBranch i k)) := by
  apply ContinuousAffineMap.ext
  intro q
  change planeModelAffineMap (nativeSectorCoordinatesCLM c n (nativeOrientedWeights i k q)) = _
  rw [← originalWeightsAffine_nativeOrientationInverse i k q]
  rfl

/-- Every actual adjusted native chart has a positive PL transition to every original six-sector edge chart. -/
theorem isPositivePLOn_nativeOrientedTransition_to_edge (i : NativeChartIndex)
    (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘
        ((nativeOrientedChart i).symm.trans (nativeOrientedChart (.inl (.edge c δ l r hl hr p)))) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
        ((nativeOrientedChart i).symm.trans (nativeOrientedChart (.inl (.edge c δ l r hl hr p)))).source ∩
          range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  rw [nativeOrientedChart_edge]
  have hcov : Subtype.val '' (nativeOrientedChart i).target ⊆ ⋃ k, nativeOrientedCell i k := by
    rintro r ⟨q, hq, rfl⟩
    exact nativeOrientedCell_cover i q hq
  apply isPositivePLOn_transition_to_edge_of_affine_inverse_branches (nativeOrientedChart i)
    (nativeOrientedCell i) (isConvexPolyhedron_nativeOrientedCell i) hcov (nativeOriginalBool i)
    (nativeOrientedWeights i) (nativeOrientedChart_inverse_branch i) c δ l r hl hr p
  intro k n
  rw [nativeEdgeForward_comp_oriented_inverse]
  exact nativeOrientationTransition_det_pos (nativeOriginalOrientationBranch i k) (.sector c n)

end TauCeti.FigureEight
