/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeInteriorBranches
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeAtlas

/-!
# Original inverse branches of the complete actual native atlas

Retain the supplied body, inherited-face, six-sector edge, and four rectangular
boundary charts. Their genuine finite original inverse cells cover each actual
target and recover the same original tetrahedron representative and weights.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Original finite inverse indices for every actual native chart, including the boundary. -/
def NativeOriginalBranch : NativeChartIndex → Type
  | .inl j => NativeInteriorBranch j
  | .inr _ => Bool × Fin 4 × Bool × Bool

instance (j : NativeChartIndex) : Fintype (NativeOriginalBranch j) := by
  cases j
  · change Fintype (NativeInteriorBranch _); infer_instance
  · change Fintype (Bool × Fin 4 × Bool × Bool); infer_instance

/-- Genuine original convex inverse cells of the complete actual native atlas. -/
def nativeOriginalCell : (j : NativeChartIndex) → NativeOriginalBranch j → Set ((ℝ × ℝ) × ℝ)
  | .inl j, k => nativeInteriorCell j k
  | .inr _, k => boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2

/-- The original tetrahedron tag of each complete native inverse branch. -/
def nativeOriginalBool : (j : NativeChartIndex) → NativeOriginalBranch j → Bool
  | .inl j, k => nativeInteriorBranchBool j k
  | .inr _, k => k.1

/-- Actual original affine inverse vertex weights of every complete native branch. -/
def nativeOriginalWeights : (j : NativeChartIndex) → NativeOriginalBranch j →
    (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))
  | .inl j, k => nativeInteriorWeights j k
  | .inr _, k => boundarySectorWeightsAffine k.1 k.2.1 (nativeBoundaryPeriod k.2.2.1)
    (nativeBoundaryPeriod k.2.2.2)

/-- Every full original native inverse cell is an actual convex polyhedron. -/
theorem isConvexPolyhedron_nativeOriginalCell (j : NativeChartIndex) (k : NativeOriginalBranch j) :
    TauCeti.IsConvexPolyhedron (nativeOriginalCell j k) := by
  cases j
  · exact isConvexPolyhedron_nativeInteriorCell _ k
  · exact isConvexPolyhedron_boundaryInverseCell _ _ _ _

/-- Every actual target of the full original native atlas is covered by its genuine inverse cells.
-/
theorem nativeOriginalCell_cover (j : NativeChartIndex) (q : NativeHalfSpace)
    (hq : q ∈ (nativeChart j).target) : q.val ∈ ⋃ k, nativeOriginalCell j k := by
  cases j with
  | inl j => exact nativeInteriorCell_cover j q.val
  | inr ad =>
    obtain ⟨a, d⟩ := ad
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d q hq
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩

/-- Every genuine complete native inverse branch recovers its exact original quotient point and
original weights. -/
theorem nativeChart_original_inverse_branch (j : NativeChartIndex) (k : NativeOriginalBranch j)
    (q : NativeHalfSpace) (hq : q ∈ (nativeChart j).target) (hc : q.val ∈ nativeOriginalCell j k) :
    ∃ x : Pieces, x.1 = nativeOriginalBool j k ∧ (x.2.val.weights : Fin 4 → ℝ) =
      nativeOriginalWeights j k q.val ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = (nativeChart j).symm q := by
  cases j with
  | inl j => exact nativeInteriorChart_inverse_branch j k q hq hc
  | inr ad =>
    obtain ⟨a, d⟩ := ad
    obtain ⟨b, i, n, m⟩ := k
    let x := boundaryInversePiece b i n m ⟨q.val, hc⟩
    exact ⟨x, rfl, rfl, (coreBoundaryChart_inverse_branch a d b i n m q hq hc).symm⟩

end TauCeti.FigureEight
