/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TransitionToEdgePL

/-!
# Genuine original inverse branches for the complete native interior atlas

The original native interior indices retain their actual body, face, and edge
chart parameters. Their one, two, or six original affine inverse branches cover
the actual targets and represent precisely the original quotient inverse.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Original finite inverse branch indices of every existing native interior chart. -/
def NativeInteriorBranch : NativeInteriorIndex → Type
  | .body _ _ => PUnit
  | .face _ _ _ => Bool
  | .edge _ _ _ _ _ _ _ => Fin 6

instance (j : NativeInteriorIndex) : Fintype (NativeInteriorBranch j) := by
  cases j
  · change Fintype PUnit; infer_instance
  · change Fintype Bool; infer_instance
  · change Fintype (Fin 6); infer_instance

/-- Actual original inverse polyhedra of every native interior chart. -/
def nativeInteriorCell : (j : NativeInteriorIndex) → NativeInteriorBranch j → Set ((ℝ × ℝ) × ℝ)
  | .body _ _, _ => univ
  | .face _ _ _, b => nativeFaceInverseCell b
  | .edge _ _ _ _ _ _ _, n => nativeEdgeInverseCell n

/-- Original tetrahedron tag on every genuine native inverse branch. -/
def nativeInteriorBranchBool : (j : NativeInteriorIndex) → NativeInteriorBranch j → Bool
  | .body b _, _ => b
  | .face _ _ _, b => b
  | .edge c _ _ _ _ _ _, n => (edgeCycleState c n).1

/-- Exact original affine inverse weights on every native interior branch. -/
def nativeInteriorWeights : (j : NativeInteriorIndex) → NativeInteriorBranch j → (((ℝ × ℝ) × ℝ)
    →ᴬ[ℝ] (Fin 4 → ℝ))
  | .body _ _, _ => nativeSectorWeightsAffine 0 0
  | .face f _ _, b => nativeFaceWeightsAffine f b
  | .edge c _ _ _ _ _ _, n => nativeSectorWeightsAffine c n

/-- Every original inverse cell of the complete native interior atlas is a genuine convex
polyhedron. -/
theorem isConvexPolyhedron_nativeInteriorCell (j : NativeInteriorIndex) (i : NativeInteriorBranch j)
    :
    TauCeti.IsConvexPolyhedron (nativeInteriorCell j i) := by
  cases j
  · exact TauCeti.isConvexPolyhedron_univ
  · exact isConvexPolyhedron_nativeFaceInverseCell i
  · exact isConvexPolyhedron_nativeEdgeInverseCell i

/-- The original inverse cells of every native interior chart cover all real model coordinates. -/
theorem nativeInteriorCell_cover (j : NativeInteriorIndex) (q : (ℝ × ℝ) × ℝ) :
    q ∈ ⋃ i, nativeInteriorCell j i := by
  cases j
  · exact mem_iUnion.mpr ⟨PUnit.unit, mem_univ q⟩
  · exact nativeFaceInverseCell_cover q
  · exact nativeEdgeInverseCell_cover q

/-- Every genuine original inverse branch represents the actual native quotient inverse chart with
its exact original affine weights. -/
theorem nativeInteriorChart_inverse_branch (j : NativeInteriorIndex) (i : NativeInteriorBranch j) (q
    : NativeHalfSpace)
    (hq : q ∈ (nativeInteriorChart j).target) (hc : q.val ∈ nativeInteriorCell j i) :
    ∃ x : Pieces, x.1 = nativeInteriorBranchBool j i ∧ (x.2.val.weights : Fin 4 → ℝ) =
      nativeInteriorWeights j i q.val ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = (nativeInteriorChart j).symm q :=
        by
  cases j with
  | body b p =>
    exact nativeSimpleChart_inverse_branch (.body b p) i q hq hc
  | face f δ p =>
    exact nativeSimpleChart_inverse_branch (.face f δ p) i q hq hc
  | edge c δ l r hl hr p =>
    obtain ⟨z, hn, hx, hw⟩ := nativeEdgeChart_inverse_branch c δ l r hl hr p q hq i hc
    refine ⟨edgeCorePiece c δ l r hl hr z, ?_, hw.symm, hx⟩
    change (edgeCycleState c z.1).1 = (edgeCycleState c i).1
    rw [hn]

end TauCeti.FigureEight
