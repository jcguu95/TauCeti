/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Original

/-!
# The saturated deleted-vertex carrier in the original quotient

The original affine face equivalence preserves deletion of the vertices. Its
restricted quotient embeds in the original quotient with exactly the ideal
vertex omitted; no replacement product carrier is used.
-/

@[expose] public noncomputable section

open Set Topology

namespace TauCeti.FigureEight

/-- The original deleted-vertex tetrahedron is open in the native simplex. -/
theorem isOpen_deletedTetrahedron : IsOpen deletedTetrahedron := by
  have h : deletedTetrahedron = ⋂ i : Fin 4, {x | x.weights i < (1 : ℝ)} := by
    ext x
    simp [deletedTetrahedron]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (Convexity.StdSimplex.continuous_weights_apply ℝ i) continuous_const

/-- A unit barycentric weight in the native tetrahedron is its original vertex. -/
theorem simplex_eq_single_of_weight_one (x : Convexity.StdSimplex ℝ (Fin 4))
    (i : Fin 4) (hi : x.weights i = 1) : x = Convexity.StdSimplex.single i := by
  have hs := x.total_of_fintype
  simp only [Fin.sum_univ_four] at hs
  have h0 := x.weights_nonneg 0
  have h1 := x.weights_nonneg 1
  have h2 := x.weights_nonneg 2
  have h3 := x.weights_nonneg 3
  apply Convexity.StdSimplex.ext
  ext j
  fin_cases i <;> norm_num at hi <;> fin_cases j <;> simp <;> linarith

/-- The deleted carrier removes exactly the four original vertices of each native simplex. -/
theorem mem_deletedTetrahedron_iff (x : Convexity.StdSimplex ℝ (Fin 4)) :
    x ∈ deletedTetrahedron ↔ ∀ i, x ≠ Convexity.StdSimplex.single i := by
  constructor
  · intro hx i he
    have hi := hx i
    rw [he] at hi
    simp at hi
  · intro hx i
    have hi := x.weights_apply_le_one i
    exact lt_of_le_of_ne hi (fun he => hx i (simplex_eq_single_of_weight_one x i he))

/-- Each generating original face identification preserves vertex deletion in both directions. -/
theorem originalFaceIdentification_deleted {x y : OriginalPieces}
    (h : OriginalFaceIdentification x y) :
    x.2 ∈ deletedTetrahedron ↔ y.2 ∈ deletedTetrahedron := by
  cases h with
  | glue f x y onFace coordinates =>
    constructor
    · intro hx i
      obtain ⟨j, rfl⟩ := (facePerm f).surjective i
      rw [coordinates]
      exact hx j
    · intro hy i
      rw [← coordinates i]
      exact hy (facePerm f i)

/-- The deleted-vertex carrier is saturated for the full original face equivalence. -/
theorem originalEqvGen_deleted {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    x.2 ∈ deletedTetrahedron ↔ y.2 ∈ deletedTetrahedron := by
  induction h with
  | rel x y h => exact originalFaceIdentification_deleted h
  | refl => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

/-- An original representative avoids the unique ideal vertex exactly when it is not a vertex. -/
theorem originalQuotient_mk_ne_idealVertex_iff (x : OriginalPieces) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ≠ idealVertex ↔
      x.2 ∈ deletedTetrahedron := by
  constructor
  · intro hx
    rw [mem_deletedTetrahedron_iff]
    intro i hi
    apply hx
    have he := originalVertex_eq_idealVertex x.1 i
    change Quotient.mk _ (x.1, x.2) = idealVertex
    rw [hi]
    exact he
  · intro hx he
    have h := (originalEqvGen_deleted (Quotient.exact he)).mp hx
    change (Convexity.StdSimplex.single (0 : Fin 4)) ∈ deletedTetrahedron at h
    have hi := h 0
    simp at hi

/-- Inclusion of the original deleted pieces in the same untruncated tetrahedra. -/
def deletedPiecesInclusion (x : DeletedPieces) : OriginalPieces := (x.1, x.2.val)

/-- The restricted relation is precisely the original prescribed affine face relation. -/
def DeletedFaceIdentification (x y : DeletedPieces) : Prop :=
  OriginalFaceIdentification (deletedPiecesInclusion x) (deletedPiecesInclusion y)

/-- The original prescribed face quotient after deleting its vertices in each piece. -/
abbrev DeletedQuotient := Quotient (Relation.EqvGen.setoid DeletedFaceIdentification)

/-- Inclusion of the deleted pieces respects their actual affine quotient equivalence. -/
theorem deletedPiecesInclusion_sound {x y : DeletedPieces}
    (h : Relation.EqvGen DeletedFaceIdentification x y) :
    Relation.EqvGen OriginalFaceIdentification (deletedPiecesInclusion x)
      (deletedPiecesInclusion y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ h
  | refl => exact Relation.EqvGen.refl _
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- The map from the actual deleted-piece quotient to the original quotient. -/
def deletedQuotientInclusion : DeletedQuotient → OriginalQuotient :=
  Quotient.lift (fun x => Quotient.mk _ (deletedPiecesInclusion x))
    (fun _ _ h => Quotient.sound (deletedPiecesInclusion_sound h))

/-- The deleted-piece quotient map is the original native quotient on representatives. -/
@[simp] theorem deletedQuotientInclusion_mk (x : DeletedPieces) :
    deletedQuotientInclusion (Quotient.mk _ x) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (deletedPiecesInclusion x) :=
  rfl

/-- The actual deleted-piece inclusion is continuous before taking the face quotient. -/
theorem continuous_deletedPiecesInclusion : Continuous deletedPiecesInclusion :=
  continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)

/-- The actual deleted-piece quotient inclusion is continuous in the quotient topology. -/
theorem continuous_deletedQuotientInclusion : Continuous deletedQuotientInclusion :=
  (continuous_quot_mk.comp continuous_deletedPiecesInclusion).quotient_lift _

/-- Restrict a native original representative without changing either tetrahedron or coordinates. -/
def deletedRepresentative (x : OriginalPieces) (hx : x.2 ∈ deletedTetrahedron) :
    DeletedPieces := (x.1, ⟨x.2, hx⟩)

/-- Original equivalence paths between deleted representatives remain within the deleted pieces. -/
theorem originalEqvGen_restrict_deleted {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    ∀ (hx : x.2 ∈ deletedTetrahedron) (hy : y.2 ∈ deletedTetrahedron),
      Relation.EqvGen DeletedFaceIdentification (deletedRepresentative x hx)
        (deletedRepresentative y hy) := by
  induction h with
  | rel x y h =>
    intro hx hy
    exact Relation.EqvGen.rel _ _ h
  | refl x =>
    intro hx hy
    exact Relation.EqvGen.refl _
  | symm x y h ih =>
    intro hx hy
    exact (ih hy hx).symm
  | trans x y z hxy hyz ihxy ihyz =>
    intro hx hz
    have hy := (originalEqvGen_deleted hxy).mp hx
    exact Relation.EqvGen.trans _ _ _ (ihxy hx hy) (ihyz hy hz)

/-- No additional identifications are introduced by inclusion in the original quotient. -/
theorem deletedQuotientInclusion_injective : Function.Injective deletedQuotientInclusion := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (originalEqvGen_restrict_deleted (Quotient.exact h)
        x.2.property y.2.property)

/-- The actual image of the deleted-piece quotient is the original quotient minus its ideal vertex. -/
theorem range_deletedQuotientInclusion : Set.range deletedQuotientInclusion =
    {q : OriginalQuotient | q ≠ idealVertex} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      exact (originalQuotient_mk_ne_idealVertex_iff (deletedPiecesInclusion x)).mpr x.2.property
  · intro hq
    induction q using Quotient.inductionOn with
    | h x =>
      have hx := (originalQuotient_mk_ne_idealVertex_iff x).mp hq
      exact ⟨Quotient.mk _ (deletedRepresentative x hx), rfl⟩

/-- The same original quotient with the unique ideal vertex deleted. -/
abbrev OriginalDeletedQuotient := {q : OriginalQuotient // q ≠ idealVertex}

/-- The native deleted-piece quotient map with its exact punctured-original target. -/
def deletedQuotientMap (x : DeletedQuotient) : OriginalDeletedQuotient :=
  ⟨deletedQuotientInclusion x, by
    have h : deletedQuotientInclusion x ∈ Set.range deletedQuotientInclusion := ⟨x, rfl⟩
    rwa [range_deletedQuotientInclusion] at h⟩

/-- The native restricted quotient map is a bijection onto the actual deleted original quotient. -/
theorem deletedQuotientMap_bijective : Function.Bijective deletedQuotientMap := by
  constructor
  · intro x y h
    exact deletedQuotientInclusion_injective (congrArg Subtype.val h)
  · intro q
    have h : q.val ∈ Set.range deletedQuotientInclusion := by
      rw [range_deletedQuotientInclusion]
      exact q.property
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩

/-- The restricted map to the actual original deleted quotient is continuous. -/
theorem continuous_deletedQuotientMap : Continuous deletedQuotientMap :=
  continuous_deletedQuotientInclusion.subtype_mk _

/-- The punctured-original target is open in the original native quotient topology. -/
theorem isOpen_originalDeletedQuotient : IsOpen {q : OriginalQuotient | q ≠ idealVertex} := by
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
      (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage]
  have he : (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      {q : OriginalQuotient | q ≠ idealVertex} =
      (fun x : OriginalPieces => x.2) ⁻¹' deletedTetrahedron := by
    ext x
    exact originalQuotient_mk_ne_idealVertex_iff x
  rw [he]
  exact isOpen_deletedTetrahedron.preimage continuous_snd

/-- The preimage of the actual punctured-original target is the same native deleted pieces. -/
def originalDeletedPreimageHomeomorph :
    ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      {q : OriginalQuotient | q ≠ idealVertex}) ≃ₜ DeletedPieces where
  toFun x := deletedRepresentative x.val
    ((originalQuotient_mk_ne_idealVertex_iff x.val).mp x.property)
  invFun x := ⟨deletedPiecesInclusion x,
    (originalQuotient_mk_ne_idealVertex_iff (deletedPiecesInclusion x)).mpr x.2.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := continuous_deletedPiecesInclusion.subtype_mk _

/-- The actual restricted face quotient is homeomorphic to the same original quotient
with its unique ideal vertex removed. -/
def deletedQuotientHomeomorph : DeletedQuotient ≃ₜ OriginalDeletedQuotient where
  toEquiv := Equiv.ofBijective deletedQuotientMap deletedQuotientMap_bijective
  continuous_toFun := continuous_deletedQuotientMap
  continuous_invFun := by
    let e := Equiv.ofBijective deletedQuotientMap deletedQuotientMap_bijective
    have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
        (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
    have hr := hq.restrictPreimage_isOpen isOpen_originalDeletedQuotient
    apply hr.continuous_iff.mpr
    have hc : Continuous (fun x => Quotient.mk
        (Relation.EqvGen.setoid DeletedFaceIdentification)
        (originalDeletedPreimageHomeomorph x)) :=
      continuous_quot_mk.comp originalDeletedPreimageHomeomorph.continuous
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ (originalDeletedPreimageHomeomorph x))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rfl

end TauCeti.FigureEight
