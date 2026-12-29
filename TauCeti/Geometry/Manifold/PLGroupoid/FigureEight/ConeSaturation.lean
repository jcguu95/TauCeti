/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeQuotient
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeOpen

/-!
# Saturation of the actual original vertex-cone locus

Original face-equivalence paths between native cone points stay in the cones
and introduce precisely the prescribed cone-side identifications.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Original native vertex-cone membership before the original face quotient. -/
def inVertexCone (x : OriginalPieces) : Prop := ∃ i, x.2 ∈ vertexCone i

/-- Each original face generator preserves membership in an actual deleted-vertex cone. -/
theorem originalFaceIdentification_inVertexCone {x y : OriginalPieces}
    (h : OriginalFaceIdentification x y) : inVertexCone x ↔ inVertexCone y := by
  cases h with
  | glue f x y onFace coordinates =>
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨facePerm f i, ?_⟩
      change 1 / 2 < y.weights (facePerm f i) ∧ y.weights (facePerm f i) < 1
      rw [coordinates i]
      exact hi
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := (facePerm f).surjective j
      refine ⟨i, ?_⟩
      change 1 / 2 < x.weights i ∧ x.weights i < 1
      rw [← coordinates i]
      exact hj

/-- The actual original cone locus is saturated under the full original face equivalence. -/
theorem originalEqvGen_inVertexCone {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) : inVertexCone x ↔ inVertexCone y := by
  induction h with
  | rel x y h => exact originalFaceIdentification_inVertexCone h
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- A native point belongs to at most one of the original open vertex cones. -/
theorem coneVertex_unique (x : Convexity.StdSimplex ℝ (Fin 4)) (i j : Fin 4)
    (hi : x ∈ vertexCone i) (hj : x ∈ vertexCone j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (vertexCone_disjoint i j hij) hi hj

/-- A representative of the same original point, retaining its unique cone index. -/
def coneRepresentative (x : OriginalPieces) (i : Fin 4) (hi : x.2 ∈ vertexCone i) :
    ConePieces := (x.1, ⟨i, ⟨x.2, hi⟩⟩)

/-- Every original face-equivalence path between actual cone points is a genuine cone-side path. -/
theorem originalEqvGen_restrict_cones {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    ∀ (i j : Fin 4) (hi : x.2 ∈ vertexCone i) (hj : y.2 ∈ vertexCone j),
      Relation.EqvGen ConeFaceIdentification (coneRepresentative x i hi)
        (coneRepresentative y j hj) := by
  induction h with
  | rel x y h =>
    cases h with
    | glue f x y onFace coordinates =>
      intro i j hi hj
      have hp : y ∈ vertexCone (facePerm f i) := by
        change 1 / 2 < y.weights (facePerm f i) ∧ y.weights (facePerm f i) < 1
        rw [coordinates i]
        exact hi
      have hjp := coneVertex_unique y j (facePerm f i) hj hp
      subst j
      exact Relation.EqvGen.rel _ _ (ConeFaceIdentification.glue f i
        ⟨x, hi⟩ ⟨y, hp⟩ onFace coordinates)
  | refl x =>
    intro i j hi hj
    have hij := coneVertex_unique x.2 i j hi hj
    subst j
    exact Relation.EqvGen.refl _
  | symm x y h ih =>
    intro i j hi hj
    exact (ih j i hj hi).symm
  | trans x y z hxy hyz ihxy ihyz =>
    intro i k hi hk
    obtain ⟨j, hj⟩ := (originalEqvGen_inVertexCone hxy).mp ⟨i, hi⟩
    exact Relation.EqvGen.trans _ _ _ (ihxy i j hi hj) (ihyz j k hj hk)

/-- Native cone inclusion is continuous in the same original two-simplex carrier. -/
theorem continuous_conePiecesOriginal : Continuous conePiecesOriginal :=
  continuous_fst.prodMk (continuous_coneSigmaInclusion.comp continuous_snd)

/-- Inclusion of the actual disjoint original cone pieces introduces no point identifications. -/
theorem conePiecesOriginal_injective : Function.Injective conePiecesOriginal := by
  intro x y h
  apply Prod.ext
  · exact congrArg (fun p : OriginalPieces => p.1) h
  · exact coneSigmaInclusion_injective (congrArg (fun p : OriginalPieces => p.2) h)

/-- The native cone pieces are open in the same original two-simplex carrier. -/
theorem isOpenMap_conePiecesOriginal : IsOpenMap conePiecesOriginal :=
  IsOpenMap.id.prodMap isOpenMap_coneSigmaInclusion

/-- The actual original cone pieces form an open embedded subspace before taking the face quotient. -/
theorem isOpenEmbedding_conePiecesOriginal : IsOpenEmbedding conePiecesOriginal :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_conePiecesOriginal
    conePiecesOriginal_injective isOpenMap_conePiecesOriginal

end TauCeti.FigureEight
