/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryFinitePeriods

/-!
# Actual finite polyhedral inverse-weight cover

The thirty-two original inverse-weight branches have closed affine cells in
real model coordinates. Every point in each actual native boundary-chart
target belongs to one of these cells, with the recovered weights equal to an
original representative of the actual inverse chart. This is a target cover;
compatibility of all chart transitions is proved separately.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Closed affine inequalities for a genuine truncated original representative. -/
def boundaryInverseCell (b : Bool) (i : Fin 4) (n m : Bool) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∀ k, 0 ≤ boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q
    k ∧
    boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q k ≤ 3 / 4}

/-- Each original inverse-weight cell is an actual finite convex polyhedron. -/
theorem isConvexPolyhedron_boundaryInverseCell (b : Bool) (i : Fin 4) (n m : Bool) :
    TauCeti.IsConvexPolyhedron (boundaryInverseCell b i n m) := by
  let A : Fin 4 → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) := fun k =>
    (ContinuousLinearMap.proj k).toContinuousAffineMap.comp
      (boundarySectorWeightsAffine b i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m))
  let g : Fin 4 × Bool → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) := fun k =>
    if k.2 then A k.1 - ContinuousAffineMap.const ℝ _ (3 / 4) else -A k.1
  have he : boundaryInverseCell b i n m = {q | ∀ k, g k q ≤ 0} := by
    ext q
    simp [boundaryInverseCell, g, A, Prod.forall, Bool.forall_bool]
  rw [he]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Every genuine inverse chart point has an original representative in one of the thirty-two affine
cells. -/
theorem coreBoundaryChart_inverse_cell (a d : Bool) (q : NativeHalfSpace)
    (hq : q ∈ (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).target) :
    ∃ x : Pieces, ∃ i : Fin 4, ∃ n m : Bool,
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x =
        (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm q ∧
      q.val ∈ boundaryInverseCell x.1 i n m ∧
      boundarySectorWeightsAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m) q.val =
        x.2.val.weights := by
  let e := coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (e.symm q)
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
      CoreBoundaryTube (torusHorizontalCut a) (torusVerticalCut d) := by
    rw [← coreBoundaryChart_source, hx]
    exact e.map_target hq
  obtain ⟨i, n, m, _, _, hw⟩ := nativeBoundaryChart_affine_representative a d x hs
  have he : e (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x) = q := by
    rw [hx]
    exact e.right_inv hq
  change boundarySectorWeightsAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod m)
    (e (Quotient.mk _ x)).val = x.2.val.weights at hw
  rw [he] at hw
  refine ⟨x, i, n, m, hx, ?_, hw⟩
  change ∀ k, 0 ≤ boundarySectorWeightsAffine x.1 i (nativeBoundaryPeriod n) (nativeBoundaryPeriod
    m) q.val k ∧ _
  rw [hw]
  have ht := x.2.property
  simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq] at ht
  exact fun k => ⟨x.2.val.weights_nonneg k, ht k⟩

/-- The actual target is covered by the finite original affine inverse-weight polyhedra. -/
theorem coreBoundaryChart_target_inverse_cover (a d : Bool) :
    Subtype.val '' (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).target ⊆
      ⋃ b : Bool, ⋃ i : Fin 4, ⋃ n : Bool, ⋃ m : Bool, boundaryInverseCell b i n m := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d q hq
  exact mem_iUnion.mpr ⟨x.1, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, hc⟩⟩⟩⟩

end TauCeti.FigureEight
