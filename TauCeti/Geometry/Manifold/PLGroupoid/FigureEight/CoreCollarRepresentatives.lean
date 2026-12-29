/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCollar
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundarySectorAffine

/-!
# Original native representatives in the actual core collar

The collar's original cone point is the same prescribed-face quotient point.
For a native simplex with one weight above one half, its actual collar link is
precisely the normalized original truncation triangle, retaining the original
tetrahedron and vertex labels. Its native torus image is the original affine
development divided by its transverse mass.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The original cone point underlying the actual native core collar. -/
def coreCollarOriginalCone (q : CoreCollarLocus) : OriginalConeEnd :=
  originalConeDeletedHomeomorph.symm
    (cutoffConeHomeomorph (coreCollarCutoffHomeomorph q)).val

/-- The original cone point of the native collar is the same original core inclusion. -/
theorem coreCollarOriginalCone_val (q : CoreCollarLocus) :
    (coreCollarOriginalCone q).val = coreOriginalInclusion q.val := rfl

/-- The actual core collar retains precisely its original cone link coordinate. -/
theorem coreCollarHomeomorph_original_link (q : CoreCollarLocus) :
    (coreCollarHomeomorph q).2 = (originalConeEndHomeomorph (coreCollarOriginalCone q)).2 := rfl

/-- The actual native collar representative of a simplex with one high original vertex weight. -/
def coreConeRepresentative (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights i) :
    CoreCollarLocus :=
  ⟨Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x, by
    change 1 / 2 < maxWeight x.2.val
    exact hi.trans_le (weight_le_maxWeight x.2.val i)⟩

/-- The original native cone simplex of the same truncated representative. -/
def coreConeSimplex (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights i) : vertexCone i :=
  ⟨x.2.val, ⟨hi, by
    have ht := x.2.property
    simp only [truncatedTetrahedron, Set.mem_iInter, Set.mem_ofPred_eq] at ht
    linarith [ht i]⟩⟩

/-- The actual normalized truncation link of one original native cone simplex. -/
def boundaryConeLink (b : Bool) (i : Fin 4) (x : vertexCone i) : BoundaryLink :=
  Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
    (b, ⟨i, boundaryTriangleHomeomorph i (vertexConeTriangle i x)⟩)

/-- The original cone quotient homeomorphism has exactly its actual normalized native link on
representatives. -/
theorem coneQuotientHomeomorph_link_mk (b : Bool) (i : Fin 4) (x : vertexCone i) :
    (coneQuotientHomeomorph (Quotient.mk (Relation.EqvGen.setoid ConeFaceIdentification) (b, ⟨i,
      x⟩))).2 =
      boundaryConeLink b i x := rfl

/-- The native core collar and the original cone quotient retain exactly the same original
representative. -/
theorem coreCollarOriginalCone_mk (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights i) :
    coreCollarOriginalCone (coreConeRepresentative x i hi) =
      originalConeQuotientHomeomorph
        (Quotient.mk (Relation.EqvGen.setoid ConeFaceIdentification) (x.1, ⟨i, coreConeSimplex x i
          hi⟩)) := by
  apply Subtype.ext
  rfl

/-- The actual native collar link at every high-weight representative is its original normalized
cutoff triangle. -/
theorem coreCollarHomeomorph_link_mk (x : Pieces) (i : Fin 4) (hi : 1 / 2 < x.2.val.weights i) :
    (coreCollarHomeomorph (coreConeRepresentative x i hi)).2 =
      boundaryConeLink x.1 i (coreConeSimplex x i hi) := by
  rw [coreCollarHomeomorph_original_link, coreCollarOriginalCone_mk]
  change (coneQuotientHomeomorph (originalConeQuotientHomeomorph.symm
    (originalConeQuotientHomeomorph _))).2 = _
  rw [Homeomorph.symm_apply_apply]
  exact coneQuotientHomeomorph_link_mk _ _ _

/-- The actual normalized original cone link maps to the same native periodic development. -/
theorem boundaryConeLink_torus (b : Bool) (i : Fin 4) (x : vertexCone i) :
    boundaryLinkTorusHomeomorph (boundaryConeLink b i x) =
      nativeTorusProjection (boundaryNormalizedPlane b i x.val.weights) := by
  have hn : 1 - x.val.weights i ≠ 0 := by have h := x.property.2; linarith
  have he (a : Fin 2) :
      boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights a =
        boundaryDevelopmentCLM b i a x.val.weights / (4 * (1 - x.val.weights i)) := by
    rw [boundaryDevelopmentCLM_apply, boundaryDevelopment_vertexCone_scale b i x a]
    field_simp [hn]
  apply Prod.ext
  · change ((boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights 0 : ℝ)
    :
      AddCircle (1 : ℝ)) = _
    rw [he]
    rfl
  · change ((boundaryDevelopment b i (boundaryTriangleMap i (vertexConeTriangle i x)).weights 1 : ℝ)
    :
      AddCircle (4 : ℝ)) = _
    rw [he]
    rfl

end TauCeti.FigureEight
