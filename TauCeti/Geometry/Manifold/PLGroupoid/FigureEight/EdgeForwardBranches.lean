/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeToSimplePL

/-!
# Original affine forward branches of actual six-sector edge charts

Closed high-endpoint weight cells select the genuine original sector within the
actual edge source. The original tetrahedron tag and actual two endpoint weights
identify that sector, preserving the true quotient chart and its affine formula.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The actual high-weight vertices of a native tube are precisely its original ordered endpoints.
-/
theorem edgeCycleState_closedHighVertices (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (z : edgeBaseTube δ l r) (i : Fin 4) :
    δ ≤ (faceStatePoint (edgeCycleState c n) z.val).2.weights i ↔
      i ∈ ({(edgeCycleState c n).2 0, (edgeCycleState c n).2 1} : Finset (Fin 4)) := by
  obtain ⟨k, rfl⟩ := (edgeCycleState c n).2.surjective i
  rw [faceStatePoint_weights]
  have h0 := z.property.1
  have h1 := z.property.2.1
  have ht := z.property.2.2.1
  have h2 := z.val.weights_nonneg 2
  have h3 := z.val.weights_nonneg 3
  simp only [Finset.mem_insert, Finset.mem_singleton, (edgeCycleState c n).2.injective.eq_iff]
  fin_cases k <;> norm_num <;> linarith


/-- Within an actual edge orbit, the original tetrahedron tag and physical endpoint pair identify
its unique sector. -/
theorem edgeCycleState_unique (c : Fin 2) (n m : Fin 6)
    (hb : (edgeCycleState c n).1 = (edgeCycleState c m).1)
    (hs : ({(edgeCycleState c n).2 0, (edgeCycleState c n).2 1} : Finset (Fin 4)) ⊆
      {(edgeCycleState c m).2 0, (edgeCycleState c m).2 1}) : n = m := by
  revert c n m
  decide

/-- The closed actual original high-endpoint cell for one edge-sector forward branch. -/
def nativeEdgeForwardCell (c : Fin 2) (n : Fin 6) (δ : ℝ) : Set (Fin 4 → ℝ) :=
  {w | δ ≤ w ((edgeCycleState c n).2 0) ∧ δ ≤ w ((edgeCycleState c n).2 1)}

/-- Original high-endpoint cells are genuine closed affine polyhedra. -/
theorem isConvexPolyhedron_nativeEdgeForwardCell (c : Fin 2) (n : Fin 6) (δ : ℝ) :
    TauCeti.IsConvexPolyhedron (nativeEdgeForwardCell c n δ) := by
  exact (TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ _ δ)
    (ContinuousLinearMap.proj ((edgeCycleState c n).2 0) : (Fin 4 → ℝ) →L[ℝ]
      ℝ).toContinuousAffineMap).inter
    (TauCeti.isConvexPolyhedron_setOf_apply_le_apply (ContinuousAffineMap.const ℝ _ δ)
      (ContinuousLinearMap.proj ((edgeCycleState c n).2 1) : (Fin 4 → ℝ) →L[ℝ]
        ℝ).toContinuousAffineMap)

/-- A genuine original representative in the actual edge source has the affine formula of any
matching closed original endpoint branch. -/
theorem nativeEdgeChart_source_forward_branch (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r)
    (x : Pieces) (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈
      (nativeInteriorChart (.edge c δ l r hl hr p)).source) (n : Fin 6)
    (hb : (edgeCycleState c n).1 = x.1)
    (hc : (x.2.val.weights : Fin 4 → ℝ) ∈ nativeEdgeForwardCell c n δ) :
    (nativeInteriorChart (.edge c δ l r hl hr p) (Quotient.mk _ x)).val =
      planeModelAffineMap (nativeSectorCoordinatesCLM c n (x.2.val.weights : Fin 4 → ℝ)) := by
  obtain ⟨z, rfl⟩ := nativeEdgeChart_source_original c δ l r hl hr p x hx
  have hn : n = z.1 := by
    apply edgeCycleState_unique c n z.1 hb
    intro i hi
    have hw : δ ≤ (faceStatePoint (edgeCycleState c z.1) z.2.val).2.weights i := by
      rcases Finset.mem_insert.mp hi with hi | hi
      · rw [hi]
        exact hc.1
      · have hi := Finset.mem_singleton.mp hi
        rw [hi]
        exact hc.2
    exact (edgeCycleState_closedHighVertices c z.1 δ l r z.2 i).mp hw
  rw [nativeEdgeChart_mk, hn]
  change planeModelHomeomorph (edgeSectorCoordinates c z.1 (edgeTubePiecesOriginal c δ l r z).2) = _
  rw [planeModelHomeomorph_apply, nativeSectorCoordinatesCLM_apply]
  rfl

end TauCeti.FigureEight
