/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FinitePolyhedralGluing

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
def nativeBoundaryTransition (a d a' d' : Bool) : OpenPartialHomeomorph NativeHalfSpace NativeHalfSpace :=
  (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm.trans
    (coreBoundaryChart (torusHorizontalCut a') (torusVerticalCut d'))

/-- Every actual native boundary-to-boundary transition is PL in the genuine dimension-three half-space model. -/
theorem isPLOn_nativeBoundaryTransition (a d a' d' : Bool) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBoundaryTransition a d a' d' ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBoundaryTransition a d a' d').source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let e' := coreBoundaryChart (torusHorizontalCut a') (torusVerticalCut d')
  let s := I.symm ⁻¹' (nativeBoundaryTransition a d a' d').source ∩ range I
  let C : (Bool × Fin 4 × Bool × Bool) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2
  refine isPLOn_of_finite_polyhedral_cover C (fun k => isConvexPolyhedron_boundaryInverseCell _ _ _ _) ?_ ?_
  · intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.2
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d (I.symm r) hq
    rw [hval] at hc
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩
  · intro k
    obtain ⟨b, i, n, m⟩ := k
    let W := boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
    have key (r : (ℝ × ℝ) × ℝ) (hr : r ∈ s ∩ C (b, i, n, m)) :
        W r ∈ boundarySectorSource b i (torusHorizontalCut a') (torusVerticalCut d') ∧
        I (nativeBoundaryTransition a d a' d' (I.symm r)) =
          boundarySectorCoordinates b i (torusHorizontalCut a') (torusVerticalCut d') (W r) := by
      have hq : I.symm r ∈ e.target := hr.1.1.1
      have hother : e.symm (I.symm r) ∈ e'.source := hr.1.1.2
      have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.1.2
      have hc : (I.symm r).val ∈ boundaryInverseCell b i n m := by rw [hval]; exact hr.2
      let x := boundaryInversePiece b i n m ⟨(I.symm r).val, hc⟩
      have hx : (x.2.val.weights : Fin 4 → ℝ) = W r := hval ▸ rfl
      have hbranch : e.symm (I.symm r) = Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x :=
        coreBoundaryChart_inverse_branch a d b i n m (I.symm r) hq hc
      have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
          CoreBoundaryTube (torusHorizontalCut a') (torusVerticalCut d') := by
        rw [← coreBoundaryChart_source, ← hbranch]
        exact hother
      have hi := boundaryInversePiece_high a d b i n m (I.symm r) hq hc
      have hw := coreBoundaryChart_sector_source (torusHorizontalCut a') (torusVerticalCut d') x i hi hs
      change (x.2.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource b i (torusHorizontalCut a') (torusVerticalCut d') at hw
      rw [hx] at hw
      refine ⟨hw, ?_⟩
      dsimp only [I]
      rw [TauCeti.modelWithCornersHalfSpace_apply]
      change (e' (e.symm (I.symm r))).val = _
      rw [hbranch, coreBoundaryChart_representative _ _ x i hi hs]
      change boundarySectorCoordinates b i (torusHorizontalCut a') (torusVerticalCut d') x.2.val.weights = _
      rw [hx]
    have hPL := (isPLOn_boundarySectorCoordinates b i (torusHorizontalCut a') (torusVerticalCut d')).comp
      (isPLOn_boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) (s ∩ C (b, i, n, m)))
      (fun r hr => (key r hr).1)
    exact hPL.congr (fun r hr => (key r hr).2)

end TauCeti.FigureEight
