/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyMaxCells

/-!
# Genuine native body-to-boundary PL transitions

The four original maximum-weight polyhedra give the true high vertex on the
actual transition source. The original affine body inverse weights therefore
feed the genuine PL boundary-sector formula at the same quotient point.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an original positive native body chart to a boundary rectangle. -/
def nativeBodyToBoundary (b : Bool) (p : CoreBody b) (a d : Bool) : OpenPartialHomeomorph
    NativeHalfSpace NativeHalfSpace :=
  (nativeInteriorChart (.body b p)).symm.trans (coreBoundaryChart (torusHorizontalCut a)
    (torusVerticalCut d))

/-- Every actual native body-to-boundary transition is PL on its genuine real model source. -/
theorem isPLOn_nativeBodyToBoundary (b : Bool) (p : CoreBody b) (a d : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBodyToBoundary b p a d ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBodyToBoundary b p a d).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e := nativeInteriorChart (.body b p)
  let e' := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let s := I.symm ⁻¹' (nativeBodyToBoundary b p a d).source ∩ range I
  let W := nativeSectorWeightsAffine 0 0
  refine isPLOn_of_finite_polyhedral_cover nativeBodyMaxCell isConvexPolyhedron_nativeBodyMaxCell
    (fun r _ => nativeBodyMaxCell_cover r) ?_
  intro i
  have key (r : (ℝ × ℝ) × ℝ) (hr : r ∈ s ∩ nativeBodyMaxCell i) :
      W r ∈ boundarySectorSource b i (torusHorizontalCut a) (torusVerticalCut d) ∧
      I (nativeBodyToBoundary b p a d (I.symm r)) = boundarySectorCoordinates b i
        (torusHorizontalCut a) (torusVerticalCut d) (W r) := by
    have hq : I.symm r ∈ e.target := hr.1.1.1
    have hother : e.symm (I.symm r) ∈ e'.source := hr.1.1.2
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply]
      using I.right_inv hr.1.2
    have hc : (I.symm r).val ∈ nativeBodyMaxCell i := by rw [hval]; exact hr.2
    obtain ⟨x, hx, hw, hi⟩ := nativeBodyMaxCell_inverse_high a d b p (I.symm r) hq hother i hc
    rw [hval] at hw
    have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x) ∈
        CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d) := by
      rw [← coreBoundaryChart_source, hx]
      exact hother
    have hws := coreBoundaryChart_sector_source (torusHorizontalCut a) (torusVerticalCut d) (b, x) i
      hi hs
    change (x.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource b i (torusHorizontalCut a)
      (torusVerticalCut d) at hws
    rw [← hw] at hws
    refine ⟨hws, ?_⟩
    dsimp only [I]
    rw [TauCeti.modelWithCornersHalfSpace_apply]
    change (e' (e.symm (I.symm r))).val = _
    rw [← hx, coreBoundaryChart_representative _ _ (b, x) i hi hs]
    change boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut d) x.val.weights =
      _
    rw [← hw]
  have hPL := (isPLOn_boundarySectorCoordinates b i (torusHorizontalCut a) (torusVerticalCut
    d)).comp
    (isPLOn_nativeSectorWeightsAffine 0 0 (s ∩ nativeBodyMaxCell i)) (fun r hr => (key r hr).1)
  exact hPL.congr (fun r hr => (key r hr).2)

end TauCeti.FigureEight
