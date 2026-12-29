/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCollarRepresentatives
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeAtlas

/-!
# Genuine boundary charts on original native simplex representatives

The actual open partial boundary chart uses the normalized link of the same
original core representative. Its native scaled values equal the original
boundary-sector formula, with the same tetrahedron, high vertex and affine
barycentric development. Every original representative of a chart-source point
has such a high vertex.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

local instance : Nonempty NativeHalfSpace := ⟨⟨0, by norm_num⟩⟩

/-- The original collar point underlying the actual boundary tube point. -/
def coreBoundaryCollarPoint (a b : ℝ) (q : CoreBoundaryTube a b) : CoreCollarLocus :=
  ⟨q.val, coreBoundaryTube_subset_collar a b q.property⟩

/-- The actual selected-collar inverse retains the same original native collar point. -/
theorem coreBoundaryTubeHomeomorph_collar (a b : ℝ) (q : CoreBoundaryTube a b) :
    ((coreBoundaryTubeHomeomorph a b).symm q).val = coreBoundaryCollarPoint a b q := by
  apply Subtype.ext
  exact congrArg (fun r : CoreBoundaryTube a b => r.val) ((coreBoundaryTubeHomeomorph a
    b).apply_symm_apply q)

/-- The original native collar link lies in the actual selected torus rectangle. -/
theorem coreBoundaryCollarPoint_link_mem (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreCollarHomeomorph (coreBoundaryCollarPoint a b q)).2 ∈ BoundaryLinkChartSource a b := by
  have h := ((coreBoundaryTubeHomeomorph a b).symm q).property
  change (coreCollarHomeomorph ((coreBoundaryTubeHomeomorph a b).symm q).val).2 ∈
    BoundaryLinkChartSource a b at h
  rw [coreBoundaryTubeHomeomorph_collar] at h
  exact h

/-- Actual unscaled boundary tangential coordinates are the genuine original collar-link torus lift.
-/
theorem coreBoundaryModelHomeomorph_tangential (a b : ℝ) (q : CoreBoundaryTube a b) :
    (coreBoundaryModelHomeomorph a b q).val.val.1 =
      torusLocalChart a b (boundaryLinkTorusHomeomorph (coreCollarHomeomorph
        (coreBoundaryCollarPoint a b q)).2) := by
  change torusLocalChart a b (boundaryLinkTorusHomeomorph
    (coreCollarHomeomorph ((coreBoundaryTubeHomeomorph a b).symm q).val).2) = _
  rw [coreBoundaryTubeHomeomorph_collar]

/-- The actual extended boundary chart retains its original genuine scaled homeomorphism on the
source. -/
theorem coreBoundaryChart_apply (a b : ℝ) (q : CoreBoundaryTube a b) :
    coreBoundaryChart a b q.val = (coreBoundaryScaledHomeomorph a b q).val := by
  let : Nonempty (boundaryScaledRegion a b) := boundaryScaledRegion_nonempty a b
  exact nativeChartFromHomeomorph_apply _ _ _ q

/-- The original high vertex recovers the actual native core radius of its same quotient
representative. -/
theorem coreConeRepresentative_radius (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights i) :
    originalMaxWeight (coreOriginalInclusion (coreConeRepresentative x i hi).val) = x.2.val.weights
      i :=
  maxWeight_vertexCone i (coreConeSimplex x i hi)

/-- The actual boundary collar point of a high-weight representative is the original native cone
point. -/
theorem coreBoundaryCollarPoint_mk (a b : ℝ) (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights
    i)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a b) :
    coreBoundaryCollarPoint a b ⟨Quotient.mk _ x, hq⟩ = coreConeRepresentative x i hi := rfl

/-- The genuine unscaled boundary lift on an original representative uses precisely its original
affine development. -/
theorem coreBoundaryModelHomeomorph_tangential_mk (a b : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a b) :
    (coreBoundaryModelHomeomorph a b ⟨Quotient.mk _ x, hq⟩).val.val.1 =
      torusLocalChart a b (nativeTorusProjection (boundaryNormalizedPlane x.1 i x.2.val.weights)) :=
        by
  rw [coreBoundaryModelHomeomorph_tangential, coreBoundaryCollarPoint_mk a b x i hi hq,
    coreCollarHomeomorph_link_mk x i hi, boundaryConeLink_torus]
  rfl

/-- An actual boundary-chart representative lies in the true original-weight boundary-sector source.
-/
theorem coreBoundaryChart_sector_source (a b : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a b) :
    (x.2.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource x.1 i a b := by
  constructor
  · exact (coreConeSimplex x i hi).property.2
  · have h := coreBoundaryCollarPoint_link_mem a b ⟨Quotient.mk _ x, hq⟩
    change boundaryLinkTorusHomeomorph (coreCollarHomeomorph (coreBoundaryCollarPoint a b
      ⟨Quotient.mk _ x, hq⟩)).2 ∈
      (torusLocalChart a b).source at h
    rw [coreBoundaryCollarPoint_mk a b x i hi hq, coreCollarHomeomorph_link_mk x i hi,
      boundaryConeLink_torus] at h
    exact h

/-- The actual native boundary chart on its original simplex representative equals the genuine
scaled original-weight formula. -/
theorem coreBoundaryChart_representative (a b : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a b) :
    (coreBoundaryChart a b (Quotient.mk _ x)).val = boundarySectorCoordinates x.1 i a b
      x.2.val.weights := by
  rw [coreBoundaryChart_apply a b ⟨Quotient.mk _ x, hq⟩]
  have hr : originalMaxWeight (coreOriginalInclusion (Quotient.mk (Relation.EqvGen.setoid
    FaceIdentification) x)) =
      x.2.val.weights i := coreConeRepresentative_radius x i hi
  have ht := coreBoundaryModelHomeomorph_tangential_mk a b x i hi hq
  apply Prod.ext
  · apply Prod.ext
    · rw [coreBoundaryScaledHomeomorph_first, hr]
      rw [congrArg Prod.fst ht]
      rfl
    · rw [coreBoundaryScaledHomeomorph_second, hr]
      rw [congrArg Prod.snd ht]
      rfl
  · rw [coreBoundaryScaledHomeomorph_height, hr]
    rfl

/-- Every original representative in an actual native boundary chart has a high original vertex and
the genuine original affine-sector formula. -/
theorem coreBoundaryChart_representative_exists (a b : ℝ) (x : Pieces)
    (hq : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a b) :
    ∃ i : Fin 4, 1 / 2 < x.2.val.weights i ∧ (x.2.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource
      x.1 i a b ∧
      (coreBoundaryChart a b (Quotient.mk _ x)).val = boundarySectorCoordinates x.1 i a b
        x.2.val.weights := by
  have hc := coreBoundaryTube_subset_collar a b hq
  change 1 / 2 < maxWeight x.2.val at hc
  obtain ⟨i, hi⟩ := maxWeight_eq_weight x.2.val
  have hxi : 1 / 2 < x.2.val.weights i := by rw [← hi]; exact hc
  exact ⟨i, hxi, coreBoundaryChart_sector_source a b x i hxi hq,
    coreBoundaryChart_representative a b x i hxi hq⟩

/-- A maximal original vertex on the actual boundary source is its genuine high vertex and gives the
exact original chart formula. -/
theorem coreBoundaryChart_source_maximum (a d : ℝ) (x : Pieces) (i : Fin 4)
    (hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a d)
    (hm : ∀ v, x.2.val.weights v ≤ x.2.val.weights i) :
    (x.2.val.weights : Fin 4 → ℝ) ∈ boundarySectorSource x.1 i a d ∧
      (coreBoundaryChart a d (Quotient.mk _ x)).val = boundarySectorCoordinates x.1 i a d
        x.2.val.weights := by
  have hhigh := coreBoundaryTube_subset_collar a d hs
  change 1 / 2 < maxWeight x.2.val at hhigh
  have hmax : maxWeight x.2.val ≤ x.2.val.weights i := maxWeight_le x.2.val (x.2.val.weights i) hm
  have hi := hhigh.trans_le hmax
  exact ⟨coreBoundaryChart_sector_source a d x i hi hs, coreBoundaryChart_representative a d x i hi
    hs⟩

end TauCeti.FigureEight
