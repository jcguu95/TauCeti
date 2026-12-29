/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CompactCutoffs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Connected native collars outside every compact radius cutoff

Each cutoff complement in the same original deleted quotient is the actual
native radial interval times its boundary torus. These connected complements
are cofinal outside compact subsets, giving the single-end criterion.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual original end beyond a native compact radial cutoff. -/
def OriginalHighEnd (c : ℝ) : Set OriginalDeletedQuotient :=
  {q | c < originalMaxWeight q.val}

/-- The actual high end is precisely the complement of its native compact radius cutoff. -/
theorem originalHighEnd_eq_compl (c : ℝ) : OriginalHighEnd c = (OriginalCompactCutoff c)ᶜ := by
  ext q
  change c < originalMaxWeight q.val ↔ ¬ originalMaxWeight q.val ≤ c
  exact not_le.symm

/-- High-end points lie in the actual original open cone end, in its unchanged native topology. -/
def highEndConeHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ
    {q : OriginalDeletedConeEnd // c < originalMaxWeight q.val.val} where
  toFun q := ⟨⟨q.val, (originalDeleted_mem_coneEnd_iff q.val).mpr (hc.trans q.property)⟩,
    q.property⟩
  invFun q := ⟨q.val.val, q.property⟩
  left_inv q := by apply Subtype.ext; rfl
  right_inv q := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The high end in actual native cone coordinates uses the same original radial cutoff. -/
def highEndCoordinatesHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ
    {p : VertexLevel × BoundaryLink // c < p.1.val} :=
  (highEndConeHomeomorph c hc).trans (originalDeletedConeEndHomeomorph.subtype (fun q => by
    rw [originalDeletedConeEndHomeomorph_level]))

/-- The native high radial interval is the actual interval above the same cutoff. -/
def highRadialProductHomeomorph (c : ℝ) (hc : 1 / 2 < c) :
    {p : VertexLevel × BoundaryLink // c < p.1.val} ≃ₜ Ioo c 1 × BoundaryLink where
  toFun p := (⟨p.val.1.val, ⟨p.property, p.val.1.property.2⟩⟩, p.val.2)
  invFun p := ⟨(⟨p.1.val, ⟨hc.trans p.1.property.1, p.1.property.2⟩⟩, p.2), p.1.property.1⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun :=
    (((continuous_subtypeVal.comp continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _

/-- The actual complement of every native compact cutoff is its radial interval times the original
boundary link. -/
def originalHighEndHomeomorph (c : ℝ) (hc : 1 / 2 < c) : OriginalHighEnd c ≃ₜ Ioo c 1 × BoundaryLink
    :=
  (highEndCoordinatesHomeomorph c hc).trans (highRadialProductHomeomorph c hc)

/-- The actual native boundary link is connected by its original eight-triangle torus homeomorphism.
-/
instance : ConnectedSpace BoundaryLink := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  exact boundaryLinkTorusHomeomorph.symm.surjective.connectedSpace
    boundaryLinkTorusHomeomorph.symm.continuous

/-- Deleted native vertex slices remain preconnected at every cutoff. -/
theorem isPreconnected_nativeVertexSlice (c : ℝ) (i : Fin 4) :
    IsPreconnected {x : Convexity.StdSimplex ℝ (Fin 4) |
      x ∈ deletedTetrahedron ∧ c < x.weights i} := by
  let s : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
    {x | x ∈ deletedTetrahedron ∧ c < x.weights i}
  have hconv : Convex ℝ ((fun x : Convexity.StdSimplex ℝ (Fin 4) =>
      (x.weights : Fin 4 → ℝ)) '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨Convexity.convexCombPair a b ha hb hab x y, ⟨?_, ?_⟩, ?_⟩
    · intro j
      rw [Convexity.StdSimplex.weights_convexCombPair]
      simp only [add_apply, smul_apply, smul_eq_mul]
      by_cases haz : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [haz, hb1] using hy.1 j
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
        have hax := mul_pos hap (sub_pos.mpr (hx.1 j))
        have hby := mul_nonneg hb (sub_nonneg.mpr (hy.1 j).le)
        nlinarith
    · rw [Convexity.StdSimplex.weights_convexCombPair]
      simp only [add_apply, smul_apply, smul_eq_mul]
      by_cases haz : a = 0
      · have hb1 : b = 1 := by linarith
        simpa [haz, hb1] using hy.2
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
        have hax := mul_pos hap (sub_pos.mpr hx.2)
        have hby := mul_nonneg hb (sub_nonneg.mpr hy.2.le)
        nlinarith [congrArg (fun t : ℝ => t * c) hab]
    · ext j
      simp [Convexity.StdSimplex.weights_convexCombPair]
  exact (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).isInducing
    |>.isPreconnected_image.mp hconv.isPreconnected

private def originalNativeDeletedMap (b : Bool) (x : deletedTetrahedron) :
    OriginalDeletedQuotient :=
  deletedQuotientHomeomorph
    (Quotient.mk (Relation.EqvGen.setoid DeletedFaceIdentification) (b, x))

private theorem continuous_originalNativeDeletedMap (b : Bool) :
    Continuous (originalNativeDeletedMap b) :=
  deletedQuotientHomeomorph.continuous.comp
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))

private def nativeHighVertexImage (c : ℝ) (b : Bool) (i : Fin 4) :
    Set OriginalDeletedQuotient :=
  originalNativeDeletedMap b '' {x : deletedTetrahedron | c < x.val.weights i}

private theorem isPreconnected_nativeHighVertexImage (c : ℝ) (b : Bool) (i : Fin 4) :
    IsPreconnected (nativeHighVertexImage c b i) := by
  have himage : Subtype.val '' {x : deletedTetrahedron | c < x.val.weights i} =
      {x : Convexity.StdSimplex ℝ (Fin 4) |
        x ∈ deletedTetrahedron ∧ c < x.weights i} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hi⟩
      exact ⟨⟨x, hx⟩, hi, rfl⟩
  have hs : IsPreconnected {x : deletedTetrahedron | c < x.val.weights i} := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact isPreconnected_nativeVertexSlice c i
  exact hs.image (originalNativeDeletedMap b)
    (continuous_originalNativeDeletedMap b).continuousOn

private theorem nativeHighVertexImage_subset (c : ℝ) (b : Bool) (i : Fin 4) :
    nativeHighVertexImage c b i ⊆ OriginalHighEnd c := by
  rintro q ⟨x, hx, rfl⟩
  change c < maxWeight x.val
  exact hx.trans_le (weight_le_maxWeight x.val i)

private theorem originalHighEnd_vertex_cover (c : ℝ) :
    OriginalHighEnd c = ⋃ k : Bool × Fin 4, nativeHighVertexImage c k.1 k.2 := by
  apply Subset.antisymm
  · intro q hq
    obtain ⟨x, hx⟩ := Quotient.mk_surjective q.val
    have hd : x.2 ∈ deletedTetrahedron :=
      (originalQuotient_mk_ne_idealVertex_iff x).mp (by rw [hx]; exact q.property)
    obtain ⟨i, hi⟩ := maxWeight_eq_weight x.2
    have hw : c < x.2.weights i := by
      change c < originalMaxWeight q.val at hq
      rw [← hx, originalMaxWeight_mk, hi] at hq
      exact hq
    apply mem_iUnion.mpr
    refine ⟨(x.1, i), ⟨x.2, hd⟩, hw, ?_⟩
    apply Subtype.ext
    exact hx
  · intro q hq
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    exact nativeHighVertexImage_subset c k.1 k.2 hk

private theorem nativeHighVertexImage_meets_highEnd (c d : ℝ) (hc : c < 1)
    (hd : d < 1) (b : Bool) (i : Fin 4) :
    (OriginalHighEnd d ∩ nativeHighVertexImage c b i).Nonempty := by
  obtain ⟨t, ht, ht1⟩ := exists_between
    (max_lt (max_lt hc hd) (by norm_num : (1 / 2 : ℝ) < 1))
  have hct := (le_max_left c d).trans (le_max_left (max c d) (1 / 2)) |>.trans_lt ht
  have hdt := (le_max_right c d).trans (le_max_left (max c d) (1 / 2)) |>.trans_lt ht
  let level : VertexLevel := ⟨t, (le_max_right (max c d) (1 / 2)).trans_lt ht, ht1⟩
  let y : LinkTriangle i := Convexity.StdSimplex.single
    ⟨i + 1, by fin_cases i <;> decide⟩
  let x := vertexConeMap i level y
  have hcone : x ∈ vertexCone i := by
    change 1 / 2 < x.weights i ∧ x.weights i < 1
    rw [vertexConeMap_vertex]
    exact level.property
  have hm : maxWeight x = t := by
    rw [maxWeight_vertexCone i ⟨x, hcone⟩, vertexConeMap_vertex]
  have hd : x ∈ deletedTetrahedron := by
    intro j
    exact (weight_le_maxWeight x j).trans_lt (hm ▸ ht1)
  refine ⟨originalNativeDeletedMap b ⟨x, hd⟩, ?_, ?_⟩
  · change d < maxWeight x
    rw [hm]
    exact hdt
  · refine ⟨⟨x, hd⟩, ?_, rfl⟩
    change c < x.weights i
    rw [vertexConeMap_vertex]
    exact hct

/-- Connectedness does not require a disjoint-cone lower cutoff. -/
theorem isConnected_originalHighEnd (c : ℝ) (hc : c < 1) :
    IsConnected (OriginalHighEnd c) := by
  obtain ⟨d, hd, hd1⟩ := exists_between
    (max_lt hc (by norm_num : (1 / 2 : ℝ) < 1))
  have hcd := (le_max_left c (1 / 2)).trans_lt hd
  have hd0 := (le_max_right c (1 / 2)).trans_lt hd
  have hbase : IsConnected (OriginalHighEnd d) := by
    let : ConnectedSpace (Ioo d (1 : ℝ)) := Subtype.connectedSpace
      ⟨Set.nonempty_Ioo.mpr hd1, isPreconnected_Ioo⟩
    let : ConnectedSpace (OriginalHighEnd d) := (originalHighEndHomeomorph d
      hd0).symm.surjective.connectedSpace
      (originalHighEndHomeomorph d hd0).symm.continuous
    exact isConnected_iff_connectedSpace.mpr inferInstance
  let S : (Bool × Fin 4) → Set OriginalDeletedQuotient := fun k =>
    OriginalHighEnd d ∪ nativeHighVertexImage c k.1 k.2
  have hpre : ∀ k, IsPreconnected (S k) := by
    intro k
    exact hbase.isPreconnected.union'
      (nativeHighVertexImage_meets_highEnd c d hc hd1 k.1 k.2)
      (isPreconnected_nativeHighVertexImage c k.1 k.2)
  have hcommon : (⋂ k, S k).Nonempty := by
    obtain ⟨q, hq⟩ := hbase.nonempty
    exact ⟨q, mem_iInter.mpr (fun _ => Or.inl hq)⟩
  have he : ⋃ k, S k = OriginalHighEnd c := by
    apply Subset.antisymm
    · intro q hq
      obtain ⟨k, hk⟩ := mem_iUnion.mp hq
      rcases hk with hk | hk
      · exact hcd.trans hk
      · exact nativeHighVertexImage_subset c k.1 k.2 hk
    · intro q hq
      rw [originalHighEnd_vertex_cover] at hq
      obtain ⟨k, hk⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨k, Or.inr hk⟩
  refine ⟨?_, he ▸ isPreconnected_iUnion hcommon hpre⟩
  obtain ⟨q, hq⟩ := hbase.nonempty
  exact ⟨q, hcd.trans hq⟩


/-- Every actual compact subset lies inside a native compact cutoff with a connected actual collar
complement. -/
theorem original_single_end_cutoff_criterion (K : Set OriginalDeletedQuotient) (hK : IsCompact K) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧ K ⊆ OriginalCompactCutoff c ∧
      IsCompact (OriginalCompactCutoff c) ∧ IsConnected (OriginalCompactCutoff c)ᶜ := by
  obtain ⟨c, hc0, hc1, hsub⟩ := originalCompactCutoff_cofinal K hK
  refine ⟨c, hc0, hc1, hsub, isCompact_originalCompactCutoff c hc1, ?_⟩
  rw [← originalHighEnd_eq_compl]
  exact isConnected_originalHighEnd c hc1

end TauCeti.FigureEight
