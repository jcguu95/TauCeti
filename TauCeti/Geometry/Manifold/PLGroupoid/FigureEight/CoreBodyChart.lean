/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyCutoff

/-!
# Genuine body charts on the native compact-core interior

The same original core inclusion identifies the actual positive-weight core
strata with the strict original body cutoff. The original affine body chart
therefore supplies an open plane chart on the actual compact-core source.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual compact-core body chart source, retaining its native original simplex tag. -/
def CoreBody (b : Bool) : Set CompactCore :=
  {q | coreOriginalInclusion q ∈ OriginalBody b ∧ q ∉ TruncationLocus}

/-- The actual native compact-core body source is open. -/
theorem isOpen_coreBody (b : Bool) : IsOpen (CoreBody b) :=
  ((isOpen_originalBody b).preimage continuous_coreOriginalInclusion).inter
    isOpen_coreWithoutTruncation

/-- The original core inclusion on the actual strict body chart source. -/
def coreBodyMap (b : Bool) (q : CoreBody b) : OriginalBodyCutoff b :=
  ⟨⟨coreOriginalInclusion q.val, q.property.1⟩,
    (core_not_mem_TruncationLocus_iff_radius_lt q.val).mp q.property.2⟩

/-- The actual core body map is bijective onto the same original native strict body cutoff. -/
theorem coreBodyMap_bijective (b : Bool) : Function.Bijective (coreBodyMap b) := by
  constructor
  · intro x y h
    exact Subtype.ext (coreOriginalInclusion_injective (congrArg (fun q : OriginalBodyCutoff b =>
      q.val.val) h))
  · intro q
    have hr : q.val.val ∈ Set.range coreOriginalInclusion := by
      rw [range_coreOriginalInclusion]
      have hq : originalMaxWeight q.val.val < 3 / 4 := q.property
      exact hq.le
    obtain ⟨x, hx⟩ := hr
    have hb : x ∈ CoreBody b := by
      constructor
      · rw [hx]; exact q.val.property
      · apply (core_not_mem_TruncationLocus_iff_radius_lt x).mpr
        rw [hx]; exact q.property
    exact ⟨⟨x, hb⟩, Subtype.ext (Subtype.ext hx)⟩

/-- The actual core body comparison is continuous in the original quotient topology. -/
theorem continuous_coreBodyMap (b : Bool) : Continuous (coreBodyMap b) :=
  ((continuous_coreOriginalInclusion.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The original inclusion identifies the actual compact-core body source with its original strict
body cutoff. -/
def coreBodyHomeomorph (b : Bool) : CoreBody b ≃ₜ OriginalBodyCutoff b where
  toEquiv := Equiv.ofBijective (coreBodyMap b) (coreBodyMap_bijective b)
  continuous_toFun := continuous_coreBodyMap b
  continuous_invFun := by
    let e := Equiv.ofBijective (coreBodyMap b) (coreBodyMap_bijective b)
    have hc : Continuous (fun q : OriginalBodyCutoff b => (e.symm q).val) := by
      apply isClosedEmbedding_coreOriginalInclusion.toIsEmbedding.continuous_iff.mpr
      have he (q : OriginalBodyCutoff b) : coreOriginalInclusion (e.symm q).val = q.val.val :=
        congrArg (fun q : OriginalBodyCutoff b => q.val.val) (e.apply_symm_apply q)
      convert (continuous_subtypeVal.comp continuous_subtypeVal : Continuous (fun q :
        OriginalBodyCutoff b => q.val.val)) using 1
      funext q
      exact he q
    change Continuous (fun q => (⟨(e.symm q).val, (e.symm q).property⟩ : CoreBody b))
    exact hc.subtype_mk _

/-- A genuine body plane chart on the same native compact core. -/
def coreBodyPlaneHomeomorph (b : Bool) : CoreBody b ≃ₜ bodyCutoffPlaneRegion 0 :=
  (coreBodyHomeomorph b).trans (originalBodyCutoffPlaneHomeomorph b)

/-- Each positive native strict-core representative is covered by its actual core body chart. -/
theorem coreBody_chart_cover (x : Pieces) (hx : x.2.val ∈ positiveTetrahedron) (hcut : x.2.val ∈
    openCoreTetrahedron) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBody x.1 := by
  constructor
  · change Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (x.1, x.2.val) ∈
    OriginalBody x.1
    exact (originalQuotient_mk_mem_body_iff x.1 _).mpr ⟨Set.mem_singleton _, hx⟩
  · exact (quotient_mk_not_mem_TruncationLocus_iff x).mpr hcut

/-- Full four-vertex support gives exactly the native positive-weight interior condition. -/
theorem supportFour_positive (x : Convexity.StdSimplex ℝ (Fin 4)) (hx : x.weights.support.card = 4)
    :
    x ∈ positiveTetrahedron := by
  have hs : x.weights.support = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [hx])
  intro i
  have hi : i ∈ x.weights.support := by rw [hs]; exact Finset.mem_univ i
  exact lt_of_le_of_ne (x.weights_nonneg i) (Finsupp.mem_support_iff.mp hi).symm

/-- Every full-support native strict-core representative is covered by an actual core body chart. -/
theorem coreSupportFour_chart_cover (x : Pieces) (hcut : x.2.val ∈ openCoreTetrahedron)
    (hx : x.2.val.weights.support.card = 4) :
    Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBody x.1 :=
  coreBody_chart_cover x (supportFour_positive x.2.val hx) hcut

end TauCeti.FigureEight
