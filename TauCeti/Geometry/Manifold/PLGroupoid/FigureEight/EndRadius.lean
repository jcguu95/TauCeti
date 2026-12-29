/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeEmbedding
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Radius

/-!
# The original end radius and its actual deleted-vertex collar

The maximum native barycentric weight descends through the same original face
quotient. It reads precisely the original radial level on the open cone end.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The original radial maximum agrees along every prescribed original face-equivalence path. -/
theorem originalEqvGen_maxWeight {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) : maxWeight x.2 = maxWeight y.2 := by
  induction h with
  | rel x y h =>
    cases h with
    | glue f x y onFace coordinates =>
      have hy : y = simplexFaceMap f x := by
        apply Convexity.StdSimplex.ext
        ext j
        obtain ⟨i, rfl⟩ := (facePerm f).surjective j
        rw [simplexFaceMap_weights]
        exact coordinates i
      rw [hy, maxWeight_simplexFaceMap]
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- The actual original native radial maximum on the same original face quotient. -/
def originalMaxWeight : OriginalQuotient → ℝ :=
  Quotient.lift (fun x => maxWeight x.2) (fun _ _ h => originalEqvGen_maxWeight h)

/-- The descended original radial maximum reads the native representative's barycentric weights. -/
@[simp] theorem originalMaxWeight_mk (x : OriginalPieces) :
    originalMaxWeight (Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x) =
      maxWeight x.2 := rfl

/-- The actual original radius is continuous in the original prescribed-face quotient topology. -/
theorem continuous_originalMaxWeight : Continuous originalMaxWeight :=
  (continuous_maxWeight.comp continuous_snd).quotient_lift _

/-- The original radius is strictly less than the ideal-vertex value on the actual deleted quotient. -/
theorem originalMaxWeight_deleted_lt (q : OriginalDeletedQuotient) : originalMaxWeight q.val < 1 := by
  obtain ⟨x, hx⟩ := Quotient.mk_surjective q.val
  have hd : x.2 ∈ deletedTetrahedron := (originalQuotient_mk_ne_idealVertex_iff x).mp (by
    rw [hx]
    exact q.property)
  rw [← hx, originalMaxWeight_mk]
  exact maxWeight_lt x.2 1 hd

/-- On an actual original vertex cone the radial maximum is its original vertex weight. -/
theorem maxWeight_vertexCone (i : Fin 4) (x : vertexCone i) :
    maxWeight x.val = x.val.weights i := by
  apply le_antisymm
  · apply maxWeight_le
    intro j
    by_cases hij : i = j
    · subst j
      rfl
    · have h := other_weight_lt_half x.val i j hij x.property.1
      exact h.le.trans x.property.1.le
  · exact weight_le_maxWeight x.val i

/-- Every original cone point avoids the unique ideal vertex in the actual original face quotient. -/
theorem originalConeEnd_ne_idealVertex (q : OriginalConeEnd) : q.val ≠ idealVertex := by
  obtain ⟨x, hx, i, hi⟩ := q.property
  rw [← hx]
  apply (originalQuotient_mk_ne_idealVertex_iff x).mpr
  intro j
  exact (weight_le_maxWeight x.2 j).trans_lt (by
    rw [maxWeight_vertexCone i ⟨x.2, hi⟩]
    exact hi.2)

/-- The actual open cone end, regarded as an open subspace of the same original deleted quotient. -/
abbrev OriginalDeletedConeEnd := {q : OriginalDeletedQuotient // q.val ∈ OriginalConeEnd}

/-- Deleting the ideal vertex does not change the topology of the actual open cone end. -/
def originalConeDeletedHomeomorph : OriginalConeEnd ≃ₜ OriginalDeletedConeEnd where
  toFun q := ⟨⟨q.val, originalConeEnd_ne_idealVertex q⟩, q.property⟩
  invFun q := ⟨q.val.val, q.property⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The native actual cone end is open in the same original deleted-vertex quotient. -/
theorem isOpen_originalDeletedConeEnd : IsOpen {q : OriginalDeletedQuotient | q.val ∈ OriginalConeEnd} :=
  isOpen_originalConeEnd.preimage continuous_subtypeVal

/-- The actual open end of the same original deleted quotient has original radial and boundary coordinates. -/
def originalDeletedConeEndHomeomorph : OriginalDeletedConeEnd ≃ₜ VertexLevel × BoundaryLink :=
  originalConeDeletedHomeomorph.symm.trans originalConeEndHomeomorph

/-- The cone-end condition on the actual deleted quotient is precisely the strict radial threshold. -/
theorem originalDeleted_mem_coneEnd_iff (q : OriginalDeletedQuotient) :
    q.val ∈ OriginalConeEnd ↔ 1 / 2 < originalMaxWeight q.val := by
  obtain ⟨x, hx⟩ := Quotient.mk_surjective q.val
  rw [← hx, originalQuotient_mk_mem_coneEnd_iff, originalMaxWeight_mk]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.1.trans_le (weight_le_maxWeight x.2 i)
  · intro hm
    obtain ⟨i, hi⟩ := maxWeight_eq_weight x.2
    refine ⟨i, ?_⟩
    change 1 / 2 < x.2.weights i ∧ x.2.weights i < 1
    rw [← hi]
    refine ⟨hm, ?_⟩
    change originalMaxWeight (Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x) < 1
    rw [hx]
    exact originalMaxWeight_deleted_lt q

/-- The actual original cone quotient radius is exactly its native radial coordinate. -/
theorem originalMaxWeight_coneQuotient (q : ConeQuotient) :
    originalMaxWeight (coneQuotientInclusion q) = (coneQuotientHomeomorph q).1.val := by
  induction q using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨b, i, x⟩
    change maxWeight x.val = x.val.weights i
    exact maxWeight_vertexCone i x

/-- The actual original end coordinates retain the original native radial maximum. -/
theorem originalConeEndHomeomorph_level (q : OriginalConeEnd) :
    (originalConeEndHomeomorph q).1.val = originalMaxWeight q.val := by
  obtain ⟨x, rfl⟩ := originalConeQuotientHomeomorph.surjective q
  change (coneQuotientHomeomorph (originalConeQuotientHomeomorph.symm
    (originalConeQuotientHomeomorph x))).1.val = originalMaxWeight (coneQuotientInclusion x)
  rw [Homeomorph.symm_apply_apply]
  exact (originalMaxWeight_coneQuotient x).symm

/-- The actual deleted-original collar reads the same original native radial maximum. -/
theorem originalDeletedConeEndHomeomorph_level (q : OriginalDeletedConeEnd) :
    (originalDeletedConeEndHomeomorph q).1.val = originalMaxWeight q.val.val :=
  originalConeEndHomeomorph_level (originalConeDeletedHomeomorph.symm q)

end TauCeti.FigureEight
