/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.RadialQuotient
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryEmbedding

/-!
# The actual compact core with its truncation locus removed

The strict-cutoff face quotient is homeomorphic to the same compact core minus
its native truncation locus. Composing the radial comparison identifies this
actual open subset with the original quotient minus its unique ideal vertex.
Identification with the manifold-model interior awaits the full PL atlas.
-/

@[expose] public noncomputable section

open Set Topology

namespace TauCeti.FigureEight

/-- Every strict-cutoff representative belongs to the original compact truncated tetrahedron. -/
theorem openCore_mem_truncated (x : openCoreTetrahedron) : x.val ∈ truncatedTetrahedron := by
  simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq]
  exact fun i => (x.property i).le

/-- Inclusion of the strict native pieces in the same compact truncated pieces. -/
def coreOpenPiecesInclusion (x : CoreOpenPieces) : Pieces :=
  (x.1, ⟨x.2.val, openCore_mem_truncated x.2⟩)

/-- The original face equivalence restricted to truncated points is exactly their core face gluing.
-/
theorem originalFaceIdentification_truncated {x y : OriginalPieces}
    (h : OriginalFaceIdentification x y) (hx : x.2 ∈ truncatedTetrahedron)
    (hy : y.2 ∈ truncatedTetrahedron) :
    FaceIdentification (x.1, ⟨x.2, hx⟩) (y.1, ⟨y.2, hy⟩) := by
  cases h with
  | glue f x y onFace coordinates =>
    exact FaceIdentification.glue f ⟨x, hx⟩ ⟨y, hy⟩ onFace coordinates

/-- Each generating compact-core gluing is the same original untruncated face gluing. -/
theorem faceIdentification_original {x y : Pieces} (h : FaceIdentification x y) :
    OriginalFaceIdentification (x.1, x.2.val) (y.1, y.2.val) := by
  cases h with
  | glue f x y onFace coordinates =>
    exact OriginalFaceIdentification.glue f x.val y.val onFace coordinates

/-- Compact-core equivalence paths are also paths in the same original face equivalence. -/
theorem eqvGen_faceIdentification_original {x y : Pieces}
    (h : Relation.EqvGen FaceIdentification x y) :
    Relation.EqvGen OriginalFaceIdentification (x.1, x.2.val) (y.1, y.2.val) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (faceIdentification_original h)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- The strict native cutoff is saturated for each original prescribed face gluing. -/
theorem originalFaceIdentification_openCore {x y : OriginalPieces}
    (h : OriginalFaceIdentification x y) :
    x.2 ∈ openCoreTetrahedron ↔ y.2 ∈ openCoreTetrahedron := by
  cases h with
  | glue f _ _ _ coordinates =>
    constructor
    · intro hx i
      obtain ⟨j, rfl⟩ := (facePerm f).surjective i
      rw [coordinates]
      exact hx j
    · intro hy i
      rw [← coordinates i]
      exact hy (facePerm f i)

/-- The strict cutoff is saturated for the full original prescribed face equivalence. -/
theorem originalEqvGen_openCore {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    x.2 ∈ openCoreTetrahedron ↔ y.2 ∈ openCoreTetrahedron := by
  induction h with
  | rel _ _ h => exact originalFaceIdentification_openCore h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihxy ihyz => exact ihxy.trans ihyz

/-- An original representative with strict cutoff, keeping its original tetrahedron tag. -/
def coreOpenRepresentative (x : OriginalPieces) (hx : x.2 ∈ openCoreTetrahedron) :
    CoreOpenPieces := (x.1, ⟨x.2, hx⟩)

/-- Original equivalence paths between strict representatives stay in the strict original pieces. -/
theorem originalEqvGen_restrict_coreOpen {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    ∀ (hx : x.2 ∈ openCoreTetrahedron) (hy : y.2 ∈ openCoreTetrahedron),
      Relation.EqvGen CoreOpenFaceIdentification (coreOpenRepresentative x hx)
        (coreOpenRepresentative y hy) := by
  induction h with
  | rel _ _ h =>
    intro hx hy
    exact Relation.EqvGen.rel _ _ h
  | refl _ =>
    intro hx _
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    intro hx hy
    exact (ih hy hx).symm
  | trans _ _ _ hxy _ ihxy ihyz =>
    intro hx hz
    have hy := (originalEqvGen_openCore hxy).mp hx
    exact Relation.EqvGen.trans _ _ _ (ihxy hx hy) (ihyz hy hz)

/-- The strict-piece quotient inclusion respects every original prescribed affine face path. -/
theorem coreOpenPiecesInclusion_sound {x y : CoreOpenPieces}
    (h : Relation.EqvGen CoreOpenFaceIdentification x y) :
    Relation.EqvGen FaceIdentification (coreOpenPiecesInclusion x) (coreOpenPiecesInclusion y) := by
  induction h with
  | rel x y h =>
    exact Relation.EqvGen.rel _ _
      (originalFaceIdentification_truncated h (openCore_mem_truncated x.2) (openCore_mem_truncated
        y.2))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- Inclusion of the actual strict-cutoff quotient into the original compact core. -/
def coreOpenQuotientInclusion : CoreOpenQuotient → CompactCore :=
  Quotient.lift (fun x => Quotient.mk _ (coreOpenPiecesInclusion x))
    (fun _ _ h => Quotient.sound (coreOpenPiecesInclusion_sound h))

/-- Inclusion of the strict pieces adds no further compact-core identifications. -/
theorem coreOpenQuotientInclusion_injective : Function.Injective coreOpenQuotientInclusion := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (originalEqvGen_restrict_coreOpen
        (eqvGen_faceIdentification_original (Quotient.exact h)) x.2.property y.2.property)

/-- A compact representative avoids the actual truncation locus exactly when its cutoff is strict.
-/
theorem quotient_mk_not_mem_TruncationLocus_iff (x : Pieces) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∉ TruncationLocus ↔
      x.2.val ∈ openCoreTetrahedron := by
  rw [quotient_mk_mem_TruncationLocus_iff]
  constructor
  · intro hx i
    have hb := x.2.property
    simp only [truncatedTetrahedron, mem_iInter, mem_ofPred_eq] at hb
    exact lt_of_le_of_ne (hb i) (fun hi => hx ⟨i, hi⟩)
  · intro hx ⟨i, hi⟩
    exact (hx i).ne hi

/-- The strict quotient image is exactly the same compact core with its truncation locus removed. -/
theorem range_coreOpenQuotientInclusion : Set.range coreOpenQuotientInclusion =
    {q : CompactCore | q ∉ TruncationLocus} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h x => exact (quotient_mk_not_mem_TruncationLocus_iff _).mpr x.2.property
  · intro hq
    induction q using Quotient.inductionOn with
    | h x =>
      have hx := (quotient_mk_not_mem_TruncationLocus_iff x).mp hq
      exact ⟨Quotient.mk _ (coreOpenRepresentative (x.1, x.2.val) hx), rfl⟩

/-- The actual compact core with the native truncation locus removed. -/
abbrev CoreWithoutTruncation := {q : CompactCore // q ∉ TruncationLocus}

/-- The strict quotient inclusion with its exact open compact-core target. -/
def coreOpenQuotientMap (x : CoreOpenQuotient) : CoreWithoutTruncation :=
  ⟨coreOpenQuotientInclusion x, by
    have h : coreOpenQuotientInclusion x ∈ Set.range coreOpenQuotientInclusion := ⟨x, rfl⟩
    rwa [range_coreOpenQuotientInclusion] at h⟩

/-- The strict quotient map is bijective onto the actual compact core minus its truncation locus. -/
theorem coreOpenQuotientMap_bijective : Function.Bijective coreOpenQuotientMap := by
  constructor
  · intro x y h
    exact coreOpenQuotientInclusion_injective (congrArg Subtype.val h)
  · intro q
    have h : q.val ∈ Set.range coreOpenQuotientInclusion := by
      rw [range_coreOpenQuotientInclusion]
      exact q.property
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Subtype.ext hx⟩

/-- The native inclusion of the strict original pieces is continuous. -/
theorem continuous_coreOpenPiecesInclusion : Continuous coreOpenPiecesInclusion :=
  continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)

/-- The strict quotient inclusion is continuous in the actual compact-core topology. -/
theorem continuous_coreOpenQuotientInclusion : Continuous coreOpenQuotientInclusion :=
  (continuous_quot_mk.comp continuous_coreOpenPiecesInclusion).quotient_lift _

/-- The strict quotient map is continuous into its actual compact-core open subset. -/
theorem continuous_coreOpenQuotientMap : Continuous coreOpenQuotientMap :=
  continuous_coreOpenQuotientInclusion.subtype_mk _

/-- The native compact-core complement of the truncation locus is open. -/
theorem isOpen_coreWithoutTruncation : IsOpen {q : CompactCore | q ∉ TruncationLocus} := by
  have hq : IsQuotientMap (@Quotient.mk' Pieces (Relation.EqvGen.setoid FaceIdentification)) :=
    isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isOpen_preimage]
  have he : (@Quotient.mk' Pieces (Relation.EqvGen.setoid FaceIdentification)) ⁻¹'
      {q : CompactCore | q ∉ TruncationLocus} =
      (fun x : Pieces => x.2.val) ⁻¹' openCoreTetrahedron := by
    ext x
    exact quotient_mk_not_mem_TruncationLocus_iff x
  rw [he]
  exact isOpen_openCoreTetrahedron.preimage (continuous_subtypeVal.comp continuous_snd)

/-- The actual preimage of the open compact-core target is the same native strict-cutoff pieces. -/
def coreOpenPreimageHomeomorph :
    ((@Quotient.mk' Pieces (Relation.EqvGen.setoid FaceIdentification)) ⁻¹'
      {q : CompactCore | q ∉ TruncationLocus}) ≃ₜ CoreOpenPieces where
  toFun x := coreOpenRepresentative (x.val.1, x.val.2.val)
    ((quotient_mk_not_mem_TruncationLocus_iff x.val).mp x.property)
  invFun x := ⟨coreOpenPiecesInclusion x,
    (quotient_mk_not_mem_TruncationLocus_iff _).mpr x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      rfl
  right_inv x := by cases x; rfl
  continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
  continuous_invFun := continuous_coreOpenPiecesInclusion.subtype_mk _

/-- The strict native face quotient is homeomorphic to the same compact core minus its cutoff locus.
-/
def coreOpenQuotientHomeomorph : CoreOpenQuotient ≃ₜ CoreWithoutTruncation where
  toEquiv := Equiv.ofBijective coreOpenQuotientMap coreOpenQuotientMap_bijective
  continuous_toFun := continuous_coreOpenQuotientMap
  continuous_invFun := by
    let e := Equiv.ofBijective coreOpenQuotientMap coreOpenQuotientMap_bijective
    have hq : IsQuotientMap (@Quotient.mk' Pieces (Relation.EqvGen.setoid FaceIdentification)) :=
      isQuotientMap_quotient_mk'
    have hr := hq.restrictPreimage_isOpen isOpen_coreWithoutTruncation
    apply hr.continuous_iff.mpr
    have hc : Continuous (fun x => Quotient.mk (Relation.EqvGen.setoid CoreOpenFaceIdentification)
        (coreOpenPreimageHomeomorph x)) := continuous_quot_mk.comp
          coreOpenPreimageHomeomorph.continuous
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ (coreOpenPreimageHomeomorph x))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rfl

/-- The same compact core minus its actual cutoff locus is homeomorphic to the original
prescribed-face quotient with its unique ideal vertex deleted. -/
def coreWithoutTruncationHomeomorph : CoreWithoutTruncation ≃ₜ OriginalDeletedQuotient :=
  coreOpenQuotientHomeomorph.symm.trans (radialQuotientHomeomorph.trans deletedQuotientHomeomorph)

end TauCeti.FigureEight
