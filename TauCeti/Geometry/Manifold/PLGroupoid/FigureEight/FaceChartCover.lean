/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FacePointStates

/-!
# Actual native compact-core face chart coverage

Every strict-cutoff point with three supported original vertices lies in a
valid open tube of the actual prescribed inherited-face gluing.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every actual two-state face interior representative admits a valid native open face tube. -/
theorem faceOrigin_chart_cover (z : Convexity.StdSimplex ℝ (Fin 4)) (hz3 : z.weights 3 = 0)
    (hz : ∀ i : Fin 3, 0 < z.weights i.castSucc) (hcut : z ∈ openCoreTetrahedron) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 3 / 4 ∧ z ∈ faceBaseTube δ := by
  let m := min (min (z.weights 0) (z.weights 1)) (z.weights 2)
  have hm : 0 < m := lt_min (lt_min (hz 0) (hz 1)) (hz 2)
  have hm0 : m ≤ z.weights 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ z.weights 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : m ≤ z.weights 2 := min_le_right _ _
  refine ⟨m / 2, by linarith, by have hc := hcut 0; linarith, ?_⟩
  constructor
  · intro i
    fin_cases i
    · exact ⟨by change m / 2 < z.weights 0; linarith, hcut 0⟩
    · exact ⟨by change m / 2 < z.weights 1; linarith, hcut 1⟩
    · exact ⟨by change m / 2 < z.weights 2; linarith, hcut 2⟩
  · rw [hz3]
    linarith

/-- Every actual strict-cutoff physical-face point lies in a valid original open face chart. -/
theorem originalFacePoint_chart_cover (b : Bool) (g : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hg : x.weights g = 0) (hx : ∀ i, i ≠ g → 0 < x.weights i) (hcut : x ∈ openCoreTetrahedron) :
    ∃ f : Fin 4, ∃ δ : ℝ, 0 < δ ∧ δ < 3 / 4 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalFaceTube f δ
        := by
  obtain ⟨f, z, he, hz3, hz⟩ := facePoint_native_state b g x hg hx
  have hzc : z ∈ openCoreTetrahedron := by
    intro k
    rw [← faceStatePoint_weights (faceTwoState f b) z k, he]
    exact hcut _
  obtain ⟨δ, hδ0, hδ, ht⟩ := faceOrigin_chart_cover z hz3 hz hzc
  refine ⟨f, δ, hδ0, hδ, ?_⟩
  exact ⟨⟨b, ⟨z, ht⟩⟩, congrArg (Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification))
    he⟩

/-- Three supported original vertices determine the unique missing physical-face vertex. -/
theorem supportThree_missing (x : Convexity.StdSimplex ℝ (Fin 4)) (hx : x.weights.support.card = 3)
    :
    ∃ g : Fin 4, x.weights g = 0 ∧ ∀ i, i ≠ g → 0 < x.weights i := by
  have hc : (Finset.univ \ x.weights.support).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, hx]
    norm_num
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  have hgs : g ∉ x.weights.support := by
    have hgm : g ∈ Finset.univ \ x.weights.support := by rw [hg]; simp
    exact (Finset.mem_sdiff.mp hgm).2
  refine ⟨g, by simpa only [Finsupp.mem_support_iff, not_not] using hgs, ?_⟩
  intro i hi
  have his : i ∈ x.weights.support := by
    by_contra hn
    have him : i ∈ Finset.univ \ x.weights.support := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
    rw [hg] at him
    exact hi (Finset.mem_singleton.mp him)
  exact lt_of_le_of_ne (x.weights_nonneg i) (Finsupp.mem_support_iff.mp his).symm

/-- Every native strict-cutoff point supported on three vertices lies in a valid actual open face
chart. -/
theorem originalSupportThree_chart_cover (b : Bool) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hcut : x ∈ openCoreTetrahedron) (hx : x.weights.support.card = 3) :
    ∃ f : Fin 4, ∃ δ : ℝ, 0 < δ ∧ δ < 3 / 4 ∧
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x) ∈ OriginalFaceTube f δ
        := by
  obtain ⟨g, hg, hpos⟩ := supportThree_missing x hx
  exact originalFacePoint_chart_cover b g x hg hpos hcut

/-- Every native strict compact-core face representative lies in an actual open core plane chart. -/
theorem coreSupportThree_chart_cover (x : Pieces) (hcut : x.2.val ∈ openCoreTetrahedron)
    (hx : x.2.val.weights.support.card = 3) :
    ∃ f : Fin 4, ∃ δ : ℝ, 0 < δ ∧ δ < 3 / 4 ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreFaceTube f δ := by
  obtain ⟨f, δ, hδ0, hδ, ht⟩ := originalSupportThree_chart_cover x.1 x.2.val hcut hx
  exact ⟨f, δ, hδ0, hδ, ht⟩

end TauCeti.FigureEight
