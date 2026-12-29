/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryToBodyPL

/-!
# Original body maximum-weight polyhedra

Four closed affine maximum-weight cells cover all real model coordinates.
On an actual body-to-boundary transition, the maximum-weight vertex in each
cell is the genuine high vertex of the same original simplex representative.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The original affine body weights whose vertex indexed by i is maximal. -/
def nativeBodyMaxCell (i : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∀ j, nativeSectorWeightsAffine 0 0 q j ≤ nativeSectorWeightsAffine 0 0 q i}

/-- Each original body maximum-weight cell is an actual finite convex polyhedron. -/
theorem isConvexPolyhedron_nativeBodyMaxCell (i : Fin 4) : TauCeti.IsConvexPolyhedron
    (nativeBodyMaxCell i) := by
  let A : Fin 4 → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) := fun k =>
    (ContinuousLinearMap.proj k).toContinuousAffineMap.comp (nativeSectorWeightsAffine 0 0)
  have he : nativeBodyMaxCell i = {q | ∀ j, (A j - A i) q ≤ 0} := by
    ext q
    simp [nativeBodyMaxCell, A]
  rw [he]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The four genuine original body maximum-weight cells cover every real model point. -/
theorem nativeBodyMaxCell_cover (q : (ℝ × ℝ) × ℝ) : q ∈ ⋃ i, nativeBodyMaxCell i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 4 =>
    nativeSectorWeightsAffine 0 0 q k) (by simp)
  exact mem_iUnion.mpr ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- On the actual body-to-boundary source, an original maximum-weight cell has the genuine high
vertex of the same inverse simplex. -/
theorem nativeBodyMaxCell_inverse_high (a d b : Bool) (p : CoreBody b) (q : NativeHalfSpace)
    (hq : q ∈ (nativeInteriorChart (.body b p)).target)
    (hs : (nativeInteriorChart (.body b p)).symm q ∈ (coreBoundaryChart (torusHorizontalCut a)
      (torusVerticalCut d)).source)
    (i : Fin 4) (hc : q.val ∈ nativeBodyMaxCell i) :
    ∃ x : truncatedTetrahedron, Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x) =
        (nativeInteriorChart (.body b p)).symm q ∧
      nativeSectorWeightsAffine 0 0 q.val = x.val.weights ∧ 1 / 2 < x.val.weights i := by
  obtain ⟨x, _, _, hx, hw⟩ := nativeBodyChart_inverse_representative b p q hq
  have hsource : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x) ∈
      CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d) := by
    rw [← coreBoundaryChart_source, hx]
    exact hs
  have hhigh := coreBoundaryTube_subset_collar (torusHorizontalCut a) (torusVerticalCut d) hsource
  change 1 / 2 < maxWeight x.val at hhigh
  have hmax : maxWeight x.val ≤ x.val.weights i := by
    apply maxWeight_le
    intro j
    have h := hc j
    rw [hw] at h
    exact h
  exact ⟨x, hx, hw, hhigh.trans_le hmax⟩

end TauCeti.FigureEight
