/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeRepresentatives

/-!
# Genuine six-sector inverse branches of the original native edge chart

Closed affine fan sectors cover the real model. Within the actual edge target,
each sector reconstructs a genuine original ordered tube representative of the
same quotient inverse chart, with exact original continuous affine weights.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Original affine transverse fan inverse in the common native model. -/
def nativeEdgeTransverseAffine (n : Fin 6) : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
  (edgeFanInverseCLM n).toContinuousAffineMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).toContinuousAffineMap.comp planeModelInverseAffine)

/-- The actual closed original fan sector in real model coordinates. -/
def nativeEdgeInverseCell (n : Fin 6) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∀ k, 0 ≤ nativeEdgeTransverseAffine n q k}

/-- Each actual native inverse fan sector is a finite convex polyhedron. -/
theorem isConvexPolyhedron_nativeEdgeInverseCell (n : Fin 6) :
    TauCeti.IsConvexPolyhedron (nativeEdgeInverseCell n) := by
  let A : Fin 2 → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) := fun k =>
    -((ContinuousLinearMap.proj k).toContinuousAffineMap.comp (nativeEdgeTransverseAffine n))
  have he : nativeEdgeInverseCell n = {q | ∀ k, A k q ≤ 0} := by
    ext q
    simp [nativeEdgeInverseCell, A]
  rw [he]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The original six closed fan sectors cover all real native model coordinates. -/
theorem nativeEdgeInverseCell_cover (q : (ℝ × ℝ) × ℝ) : q ∈ ⋃ n, nativeEdgeInverseCell n := by
  obtain ⟨⟨n, v⟩, hfan⟩ := edgeFanPieceMap_surjective (planeModelHomeomorph.symm q).2
  change edgeFanLinearMap n v.val = (planeModelHomeomorph.symm q).2 at hfan
  refine mem_iUnion.mpr ⟨n, ?_⟩
  intro k
  change 0 ≤ edgeFanInverseCLM n (planeModelInverseAffine q).2 k
  rw [edgeFanInverseCLM_apply, ← planeModelHomeomorph_symm_apply, ← hfan, edgeFanLinear_left_inv]
  exact v.property k

/-- Every original edge inverse sector in the actual target reconstructs the same quotient inverse
and original affine weights. -/
theorem nativeEdgeChart_inverse_branch (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (p : CoreEdgeTube c δ l r)
    (q : NativeHalfSpace) (hq : q ∈ (nativeInteriorChart (.edge c δ l r hl hr p)).target)
    (n : Fin 6) (hc : q.val ∈ nativeEdgeInverseCell n) :
    ∃ z : EdgeTubePieces δ l r, z.1 = n ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (edgeCorePiece c δ l r hl hr z) =
        (nativeInteriorChart (.edge c δ l r hl hr p)).symm q ∧
      nativeSectorWeightsAffine c n q.val = (edgeTubePiecesOriginal c δ l r z).2.weights := by
  let e := nativeInteriorChart (.edge c δ l r hl hr p)
  have ht : planeModelHomeomorph.symm q.val ∈ edgeTubePlaneRegion δ l r := by
    simpa only [nativeInteriorChart_target, nativeInteriorTarget, planeModelRegion, mem_ofPred_eq]
      using hq
  let t : edgeTubePlaneRegion δ l r := ⟨planeModelHomeomorph.symm q.val, ht⟩
  have hv : ∀ k, 0 ≤ edgeFanLinearInverse n t.val.2 k := by
    intro k
    have h := hc k
    change 0 ≤ edgeFanInverseCLM n (planeModelInverseAffine q.val).2 k at h
    rw [edgeFanInverseCLM_apply, ← planeModelHomeomorph_symm_apply] at h
    exact h
  let ts : edgeTubePlaneSector n δ l r := ⟨t, edgeTubePlaneRegion_sector_mem n δ l r t hv⟩
  let z : EdgeTubePieces δ l r := ⟨n, edgeTubeSectorInverse c n δ l r ts, edgeTubeSectorInverse_mem
    c n δ l r ts⟩
  have hz : edgeTubeCoordinates c δ l r z = t.val := edgeTubeSectorInverse_coordinates c n δ l r ts
  have hreal : planeModelHomeomorph (edgeTubeCoordinates c δ l r z) = q.val := by
    rw [hz]
    exact planeModelHomeomorph.apply_symm_apply q.val
  have hchart : e (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (edgeCorePiece c δ l r hl
    hr z)) = q := by
    apply Subtype.ext
    exact (nativeEdgeChart_mk c δ l r hl hr p z).trans hreal
  have hleft := e.left_inv (by
    rw [nativeInteriorChart_source]
    exact (coreEdgeRepresentative c δ l r hl hr z).property)
  refine ⟨z, rfl, ?_, ?_⟩
  · exact ((congrArg e.symm hchart).symm.trans hleft).symm
  · exact (congrArg (nativeSectorWeightsAffine c n) hreal).symm.trans
      (nativeSectorWeightsAffine_left_inv c n (edgeTubePiecesOriginal c δ l r z).2)

end TauCeti.FigureEight
