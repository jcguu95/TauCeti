/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeInteriorBranches

/-!
# Genuine complete native interior PL transitions

The actual native chart transitions retain their original compact-core source
and half-space model. Original affine inverse branches and original forward
representatives establish PL compatibility at every inherited face seam.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Any genuine original affine inverse cover gives PL transitions to every existing native interior
chart. -/
theorem isPLOn_transition_to_interior_of_affine_inverse_branches {ι : Type*} [Finite ι]
    (e : OpenPartialHomeomorph CompactCore NativeHalfSpace)
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hcover : Subtype.val '' e.target ⊆ ⋃ i, C i)
    (B : ι → Bool) (W : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
    (hbranch : ∀ i q, q ∈ e.target → q.val ∈ C i → ∃ x : Pieces,
      x.1 = B i ∧ (x.2.val.weights : Fin 4 → ℝ) = W i q.val ∧
        Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x = e.symm q)
    (j : NativeInteriorIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ (e.symm.trans (nativeInteriorChart j)) ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (e.symm.trans (nativeInteriorChart
        j)).source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  cases j with
  | body b p =>
    exact isPLOn_transition_of_affine_inverse_branches e (nativeInteriorChart (.body b p)) C hC
      hcover B W hbranch
      (nativeSimpleForward (.body b p)) (nativeSimpleChart_source_mk (.body b p))
  | face f δ p =>
    exact isPLOn_transition_of_affine_inverse_branches e (nativeInteriorChart (.face f δ p)) C hC
      hcover B W hbranch
      (nativeSimpleForward (.face f δ p)) (nativeSimpleChart_source_mk (.face f δ p))
  | edge c δ l r hl hr p =>
    exact isPLOn_transition_to_edge_of_affine_inverse_branches e C hC hcover B W hbranch c δ l r hl
      hr p

/-- The transition between two of the existing original interior charts. -/
def nativeInteriorTransition (j j' : NativeInteriorIndex) : OpenPartialHomeomorph NativeHalfSpace
    NativeHalfSpace :=
  (nativeInteriorChart j).symm.trans (nativeInteriorChart j')

/-- Every actual interior transition is PL on its true real model source. -/
theorem isPLOn_nativeInteriorTransition (j j' : NativeInteriorIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeInteriorTransition j j' ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeInteriorTransition j j').source ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  apply isPLOn_transition_to_interior_of_affine_inverse_branches (nativeInteriorChart j)
    (nativeInteriorCell j) (isConvexPolyhedron_nativeInteriorCell j) _
    (nativeInteriorBranchBool j) (nativeInteriorWeights j) (nativeInteriorChart_inverse_branch j)
    j'
  rintro q ⟨r, _, rfl⟩
  exact nativeInteriorCell_cover j r.val

/-- The genuine transition from an existing native boundary rectangle to an original interior chart.
-/
def nativeBoundaryToInterior (a d : Bool) (j : NativeInteriorIndex) : OpenPartialHomeomorph
    NativeHalfSpace NativeHalfSpace :=
  (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d)).symm.trans (nativeInteriorChart j)

/-- Every actual boundary-to-interior transition is PL on its true real model source. -/
theorem isPLOn_nativeBoundaryToInterior (a d : Bool) (j : NativeInteriorIndex) :
    TauCeti.IsPLOn
      (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) ∘ nativeBoundaryToInterior a d j ∘
        (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm)
      ((TauCeti.modelWithCornersHalfSpace (ℝ × ℝ)).symm ⁻¹' (nativeBoundaryToInterior a d j).source
        ∩
        range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) := by
  let C : (Bool × Fin 4 × Bool × Bool) → Set ((ℝ × ℝ) × ℝ) := fun k =>
    boundaryInverseCell k.1 k.2.1 k.2.2.1 k.2.2.2
  let W : (Bool × Fin 4 × Bool × Bool) → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)) := fun k =>
    boundarySectorWeightsAffine k.1 k.2.1 (nativeBoundaryPeriod k.2.2.1) (nativeBoundaryPeriod
      k.2.2.2)
  apply isPLOn_transition_to_interior_of_affine_inverse_branches
    (coreBoundaryChart (torusHorizontalCut a) (torusVerticalCut d))
    C (fun k => isConvexPolyhedron_boundaryInverseCell _ _ _ _) _ (fun k => k.1) W _
    j
  · rintro r ⟨q, hq, rfl⟩
    obtain ⟨x, i, n, m, _, hc, _⟩ := coreBoundaryChart_inverse_cell a d q hq
    exact mem_iUnion.mpr ⟨(x.1, i, n, m), hc⟩
  · intro k q hq hc
    obtain ⟨b, i, n, m⟩ := k
    let x := boundaryInversePiece b i n m ⟨q.val, hc⟩
    exact ⟨x, rfl, rfl, (coreBoundaryChart_inverse_branch a d b i n m q hq hc).symm⟩

end TauCeti.FigureEight
