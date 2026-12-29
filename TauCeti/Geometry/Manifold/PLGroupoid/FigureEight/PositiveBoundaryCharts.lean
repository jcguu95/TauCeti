/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveBoundaryBranches

/-!
# Actual positive transitions from the complete native atlas to boundary charts

Intersect every actual adjusted inverse cell with the four original maximum
weight cells. On the true transition source each maximum vertex is the genuine
original high vertex of the same original quotient representative. The exact
local torus-period branches then yield positive PL compatibility at all seams.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual transition from an adjusted original native chart to a boundary rectangle. -/
def nativeOrientedToBoundary (j : NativeChartIndex) (a d : Bool) : OpenPartialHomeomorph NativeHalfSpace NativeHalfSpace :=
  (nativeOrientedChart j).symm.trans (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))

/-- On every true original transition cell the adjusted inverse weights give exactly the original boundary-sector source and chart formula. -/
theorem nativeOrientedToBoundary_branch (j : NativeChartIndex) (a d : Bool)
    (k : NativeOriginalBranch j) (i : Fin 4) (r : (ℝ × ℝ) × ℝ)
    (hr : r ∈ ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹'
      (nativeOrientedToBoundary j a d).source ∩ range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ∩
        (nativeOrientedCell j k ∩ nativeWeightMaxCell (nativeOrientedWeights j k) i)) :
    nativeOrientedWeights j k r ∈ boundarySectorSource (nativeOriginalBool j k) i
      (torusHorizontalCut a) (torusVerticalCut d) ∧
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
      (nativeOrientedToBoundary j a d ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm r)) =
        boundarySectorCoordinates (nativeOriginalBool j k) i (torusHorizontalCut a)
          (torusVerticalCut d) (nativeOrientedWeights j k r) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e := nativeOrientedChart j
  let e' := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let W := nativeOrientedWeights j k
  let b := nativeOriginalBool j k
  have hq : I.symm r ∈ e.target := hr.1.1.1
  have hother : e.symm (I.symm r) ∈ e'.source := hr.1.1.2
  have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.1.2
  have hc : (I.symm r).val ∈ nativeOrientedCell j k := by rw [hval]; exact hr.2.1
  obtain ⟨x, hb, hw, hx⟩ := nativeOrientedChart_inverse_branch j k (I.symm r) hq hc
  rw [hval] at hw
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
      CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d) := by
    rw [← coreBoundaryChart_source, hx]
    exact hother
  have hm : ∀ l, x.2.val.weights l ≤ x.2.val.weights i := by
    intro l
    have h := hr.2.2 l
    change W r l ≤ W r i at h
    rw [← hw] at h
    exact h
  obtain ⟨hws, hformula⟩ := coreBoundaryChart_source_maximum
    (torusHorizontalCut a) (torusVerticalCut d) x i hs hm
  change (x.2.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource x.1 i (torusHorizontalCut a) (torusVerticalCut d) at hws
  rw [hw, hb] at hws
  refine ⟨hws, ?_⟩
  rw [TauCeti.modelWithCornersHalfSpace_apply]
  change (e' (e.symm (I.symm r))).val = _
  rw [← hx, hformula]
  rw [hw, hb]

/-- Every actual adjusted native-to-boundary transition is PL on its genuine real model source. -/
theorem isPositivePLOn_nativeOrientedToBoundary (j : NativeChartIndex) (a d : Bool) :
    IsPositivePLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeOrientedToBoundary j a d ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeOrientedToBoundary j a d).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let I := TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)
  let e := nativeOrientedChart j
  let e' := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  let s := I.symm ⁻¹' (nativeOrientedToBoundary j a d).source ∩ range I
  let C : (NativeOriginalBranch j × Fin 4) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    nativeOrientedCell j k.1 ∩ nativeWeightMaxCell (nativeOrientedWeights j k.1) k.2
  refine isPositivePLOn_of_finite_polyhedral_cover C (fun k =>
    (isConvexPolyhedron_nativeOrientedCell j k.1).inter
      (isConvexPolyhedron_nativeWeightMaxCell (nativeOrientedWeights j k.1) k.2)) ?_ ?_
  · intro r hr
    have hq : I.symm r ∈ e.target := hr.1.1
    have hval : (I.symm r).val = r := by simpa only [I, TauCeti.modelWithCornersHalfSpace_apply] using I.right_inv hr.2
    obtain ⟨k, hk⟩ := mem_iUnion.mp (nativeOrientedCell_cover j (I.symm r) hq)
    rw [hval] at hk
    obtain ⟨i, hi⟩ := mem_iUnion.mp (nativeWeightMaxCell_cover (nativeOrientedWeights j k) r)
    exact mem_iUnion.mpr ⟨(k, i), hk, hi⟩
  · intro k
    obtain ⟨k, i⟩ := k
    let W := nativeOrientedWeights j k
    let b := nativeOriginalBool j k
    have key := fun (r : (ℝ × ℝ) × ℝ) (hr : r ∈ s ∩ C (k, i)) =>
      nativeOrientedToBoundary_branch j a d k i r hr
    have hPL := isPositivePLOn_boundarySector_comp_orientedWeights j k b i
      (torusHorizontalCut a) (torusVerticalCut d) (s ∩ C (k, i)) (fun r hr => (key r hr).1)
    exact hPL.congr (fun r hr => (key r hr).2)

end TauCeti.FigureEight
