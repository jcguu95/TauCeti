/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.AffineTransitionBranches

/-!
# Actual original body and inherited-face affine branch data

These indices select the existing native body and face charts. Their genuine
original inverse covers have one or two affine branches, respectively. The
original forward chart formulas are affine for each original tetrahedron tag.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Select an original native body or inherited-face chart, retaining all original parameters and
source point. -/
inductive NativeSimpleIndex where
  | body (b : Bool) (p : CoreBody b)
  | face (f : Fin 4) (δ : ℝ) (p : CoreFaceTube f δ)

/-- The selected chart is one of the original native interior charts. -/
def nativeSimpleChart : NativeSimpleIndex → OpenPartialHomeomorph CompactCore NativeHalfSpace
  | .body b p => nativeInteriorChart (.body b p)
  | .face f δ p => nativeInteriorChart (.face f δ p)

/-- Original finite inverse branch indices of each actual selected chart. -/
def NativeSimpleBranch : NativeSimpleIndex → Type
  | .body _ _ => PUnit
  | .face _ _ _ => Bool

instance (j : NativeSimpleIndex) : Fintype (NativeSimpleBranch j) := by
  cases j
  · change Fintype PUnit; infer_instance
  · change Fintype Bool; infer_instance

/-- The actual original convex inverse cell for the selected body or face branch. -/
def nativeSimpleCell : (j : NativeSimpleIndex) → NativeSimpleBranch j → Set ((ℝ × ℝ) × ℝ)
  | .body _ _, _ => univ
  | .face _ _ _, b => nativeFaceInverseCell b

/-- The original tetrahedron tag of each actual inverse representative. -/
def nativeSimpleBranchBool : (j : NativeSimpleIndex) → NativeSimpleBranch j → Bool
  | .body b _, _ => b
  | .face _ _ _, b => b

/-- Genuine continuous affine original vertex weights on each actual selected inverse branch. -/
def nativeSimpleWeights : (j : NativeSimpleIndex) → NativeSimpleBranch j → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin
    4 → ℝ))
  | .body _ _, _ => nativeSectorWeightsAffine 0 0
  | .face f _ _, b => nativeFaceWeightsAffine f b

/-- The selected native chart's genuine affine forward formula on original vertex weights. -/
def nativeSimpleForward : NativeSimpleIndex → Bool → ((Fin 4 → ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ))
  | .body _ _, _ => planeModelAffineMap.comp (nativeSectorCoordinatesCLM 0 0).toContinuousAffineMap
  | .face f _ _, b => planeModelAffineMap.comp (nativeFaceCoordinatesCLM f b).toContinuousAffineMap

/-- Every selected original inverse cell is an actual convex polyhedron. -/
theorem isConvexPolyhedron_nativeSimpleCell (j : NativeSimpleIndex) (i : NativeSimpleBranch j) :
    TauCeti.IsConvexPolyhedron (nativeSimpleCell j i) := by
  cases j
  · exact TauCeti.isConvexPolyhedron_univ
  · exact isConvexPolyhedron_nativeFaceInverseCell i

/-- The selected original inverse cells cover every real model coordinate. -/
theorem nativeSimpleCell_cover (j : NativeSimpleIndex) (q : (ℝ × ℝ) × ℝ) :
    q ∈ ⋃ i, nativeSimpleCell j i := by
  cases j
  · exact mem_iUnion.mpr ⟨PUnit.unit, mem_univ q⟩
  · exact nativeFaceInverseCell_cover q

/-- Every original branch in the actual target represents the same quotient inverse chart and exact
original affine weights. -/
theorem nativeSimpleChart_inverse_branch (j : NativeSimpleIndex) (i : NativeSimpleBranch j) (q :
    NativeHalfSpace)
    (hq : q ∈ (nativeSimpleChart j).target) (hc : q.val ∈ nativeSimpleCell j i) :
    ∃ x : Pieces, x.1 = nativeSimpleBranchBool j i ∧ (x.2.val.weights : Fin 4 → ℝ) =
      nativeSimpleWeights j i q.val ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = (nativeSimpleChart j).symm q := by
  cases j with
  | body b p =>
    obtain ⟨x, _, _, hx, hw⟩ := nativeBodyChart_inverse_representative b p q hq
    exact ⟨(b, x), rfl, hw.symm, hx⟩
  | face f δ p =>
    obtain ⟨z, hz, hx, hw⟩ := nativeFaceChart_inverse_branch f δ p q hq i hc
    refine ⟨faceCorePiece f δ z, ?_, hw.symm, hx⟩
    exact hz

/-- Every actual source representative uses precisely the selected chart's original affine forward
formula. -/
theorem nativeSimpleChart_source_mk (j : NativeSimpleIndex) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeSimpleChart j).source)
      :
    (nativeSimpleChart j (Quotient.mk _ x)).val = nativeSimpleForward j x.1 x.2.val.weights := by
  cases j with
  | body b p =>
    change (nativeInteriorChart (.body b p) (Quotient.mk _ x)).val =
      planeModelAffineMap ((nativeSectorCoordinatesCLM 0 0) (x.2.val.weights : Fin 4 → ℝ))
    rw [nativeBodyChart_source_mk b p x hx, planeModelHomeomorph_apply]
    rw [← nativeSectorCoordinatesCLM_apply 0 0 x.2.val]
  | face f δ p => exact nativeFaceChart_source_mk f δ p x hx

end TauCeti.FigureEight
