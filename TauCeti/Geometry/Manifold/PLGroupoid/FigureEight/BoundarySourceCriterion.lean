/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryInverseModel

/-!
# Original representative criterion for actual native boundary sources

For an original truncated simplex with one high weight, membership in the
actual quotient boundary tube is exactly membership of its original normalized
periodic development in the selected torus chart. The reverse implication uses
the same original collar point, retaining the actual quotient topology.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The normalized original periodic-plane source puts the same high-weight quotient representative
in the actual boundary tube. -/
theorem coreBoundaryTube_mk_of_normalized_source (a d : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i)
    (hs : nativeTorusProjection (boundaryNormalizedPlane x.1 i x.2.val.weights) ∈ (torusLocalChart a
      d).source) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a d := by
  refine ⟨coreConeRepresentative x i hi, ?_, rfl⟩
  change boundaryLinkTorusHomeomorph (coreCollarHomeomorph (coreConeRepresentative x i hi)).2 ∈
    (torusLocalChart a d).source
  rw [coreCollarHomeomorph_link_mk, boundaryConeLink_torus]
  exact hs

/-- The actual native boundary tube source has exactly the original normalized torus-chart criterion
at every high-weight representative. -/
theorem coreBoundaryTube_mk_iff (a d : ℝ) (x : Pieces) (i : Fin 4)
    (hi : 1 / 2 < x.2.val.weights i) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBoundaryTube a d ↔
      nativeTorusProjection (boundaryNormalizedPlane x.1 i x.2.val.weights) ∈ (torusLocalChart a
        d).source := by
  constructor
  · exact fun hq => (coreBoundaryChart_sector_source a d x i hi hq).2
  · exact coreBoundaryTube_mk_of_normalized_source a d x i hi

end TauCeti.FigureEight
