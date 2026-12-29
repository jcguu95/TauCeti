/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyInverseRepresentatives

/-!
# Genuine native boundary-to-body PL transitions

Every actual boundary inverse-weight branch represents the same original
compact-core point. If it is in the body source, its actual body model formula
is the common affine map on the recovered original weights. The thirty-two
original convex polyhedra cover the actual transition source.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an original native boundary rectangle to a genuine body chart. -/
def nativeBoundaryToBody (a d b : Bool) (p : CoreBody b) : OpenPartialHomeomorph NativeHalfSpace
    NativeHalfSpace :=
  (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm.trans (nativeInteriorChart
    (.body b p))

/-- Every actual native boundary-to-body transition is PL on its genuine real model source. -/
theorem isPLOn_nativeBoundaryToBody (a d b : Bool) (p : CoreBody b) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBoundaryToBody a d b p ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBoundaryToBody a d b p).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let e' := nativeInteriorChart (.body b p)
  let s := I.symm ⁻¹' (nativeBoundaryToBody a d b p).source ∩ range I
  let C : (Bool × Fin 4 × Bool × Bool) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2
  refine isPLOn_of_finite_polyhedral_cover C (fun k => isConvexPolyhedron_boundaryInverseCell _ _ _
    _) ?_ ?_
  · intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
      using I.right_inv hr.2
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d (I.symm r) hq
    rw [hval] at hc
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩
  · intro k
    obtain ⟨b', i, n, m⟩ := k
    let W := boundarySectorWeightsAffine b' i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
    let A := planeModelAffineMap.comp ((nativeSectorCoordinatesCLM 0 0).toContinuousAffineMap.comp
      W)
    refine (TauCeti.isPLOn_continuousAffineMap A (s ∩ C (b', i, n, m))).congr ?_
    intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1.1
    have hother : e.symm (I.symm r) ∈ e'.source := hr.1.1.2
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
      using I.right_inv hr.1.2
    have hc : (I.symm r).val ∈ boundaryInverseCell b' i n m := by rw [hval]; exact hr.2
    let x := boundaryInversePiece b' i n m ⟨(I.symm r).val, hc⟩
    have hx : (x.2.val.weights : Fin 4 → ℝ) = W r := hval ▸ rfl
    have hbranch : e.symm (I.symm r) = Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x :=
      coreBoundaryChart_inverse_branch a d b' i n m (I.symm r) hq hc
    have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ e'.source := by
      rw [← hbranch]
      exact hother
    change I (e' (e.symm (I.symm r))) = A r
    dsimp only [I]
    rw [TauCeti.modelWithCornersHalfSpace_apply, hbranch, nativeBodyChart_source_mk b p x hs,
      planeModelHomeomorph_apply]
    change planeModelAffineMap (edgeSectorCoordinates 0 0 x.2.val) = planeModelAffineMap
      (nativeSectorCoordinatesCLM 0 0 (W r))
    rw [← hx, nativeSectorCoordinatesCLM_apply]

end TauCeti.FigureEight
