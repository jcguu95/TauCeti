/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreHausdorff
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CompactCutoffs

/-!
# The actual core and its original compact cutoff

The original inclusion identifies the same native compact core with the radius
sublevel at three quarters. Its actual truncation locus is the corresponding
level set, with the native eight-triangle quotient topology.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The ideal vertex has original native radius one. -/
@[simp] theorem originalMaxWeight_idealVertex : originalMaxWeight idealVertex = 1 := by
  change maxWeight (Convexity.StdSimplex.single (0 : Fin 4)) = 1
  simp [maxWeight]

/-- The original inclusion of the actual core has precisely the common native cutoff bound. -/
theorem originalMaxWeight_core_le (x : CompactCore) : originalMaxWeight (coreOriginalInclusion x) ≤
    3 / 4 := by
  induction x using Quotient.inductionOn with
  | h x =>
    change maxWeight x.2.val ≤ 3 / 4
    apply maxWeight_le
    simpa only [truncatedTetrahedron, Set.mem_iInter, Set.mem_ofPred_eq] using x.2.property

/-- The actual core inclusion has exactly the original native radius cutoff as its image. -/
theorem range_coreOriginalInclusion : Set.range coreOriginalInclusion =
    {q : OriginalQuotient | originalMaxWeight q ≤ 3 / 4} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact originalMaxWeight_core_le x
  · intro hq
    induction q using Quotient.inductionOn with
    | h x =>
      have hx : x.2 ∈ truncatedTetrahedron := by
        simp only [truncatedTetrahedron, Set.mem_iInter, Set.mem_ofPred_eq]
        exact fun i => (weight_le_maxWeight x.2 i).trans hq
      exact ⟨Quotient.mk _ (truncatedRepresentative x hx), rfl⟩

/-- The actual core avoids the original unique ideal vertex. -/
theorem coreOriginalInclusion_ne_idealVertex (x : CompactCore) : coreOriginalInclusion x ≠
    idealVertex := by
  intro h
  have hb := originalMaxWeight_core_le x
  rw [h, originalMaxWeight_idealVertex] at hb
  norm_num at hb

/-- The same original core inclusion with its exact native compact cutoff target. -/
def coreOriginalCutoffMap (x : CompactCore) : OriginalCompactCutoff (3 / 4) :=
  ⟨⟨coreOriginalInclusion x, coreOriginalInclusion_ne_idealVertex x⟩, originalMaxWeight_core_le x⟩

/-- The actual core map is bijective onto the same original native compact cutoff. -/
theorem coreOriginalCutoffMap_bijective : Function.Bijective coreOriginalCutoffMap := by
  constructor
  · intro x y h
    exact coreOriginalInclusion_injective (congrArg (fun q : OriginalCompactCutoff (3 / 4) =>
      q.val.val) h)
  · intro q
    have hr : q.val.val ∈ Set.range coreOriginalInclusion := by
      rw [range_coreOriginalInclusion]
      exact q.property
    obtain ⟨x, hx⟩ := hr
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩

/-- The actual core map to the original native compact cutoff is continuous. -/
theorem continuous_coreOriginalCutoffMap : Continuous coreOriginalCutoffMap :=
  (continuous_coreOriginalInclusion.subtype_mk _).subtype_mk _

/-- The same native core is homeomorphic to the actual original compact radius cutoff. -/
def coreOriginalCutoffHomeomorph : CompactCore ≃ₜ OriginalCompactCutoff (3 / 4) :=
  (Equiv.ofBijective coreOriginalCutoffMap
    coreOriginalCutoffMap_bijective).toHomeomorphOfContinuousClosed
    continuous_coreOriginalCutoffMap continuous_coreOriginalCutoffMap.isClosedMap

/-- The actual cutoff locus in the native core is precisely the original radius level three
quarters. -/
theorem mem_TruncationLocus_iff_originalMaxWeight (q : CompactCore) :
    q ∈ TruncationLocus ↔ originalMaxWeight (coreOriginalInclusion q) = 3 / 4 := by
  induction q using Quotient.inductionOn with
  | h x =>
    rw [quotient_mk_mem_TruncationLocus_iff]
    change onTruncation x ↔ maxWeight x.2.val = 3 / 4
    constructor
    · rintro ⟨i, hi⟩
      apply le_antisymm (originalMaxWeight_core_le (Quotient.mk _ x))
      rw [← hi]
      exact weight_le_maxWeight x.2.val i
    · intro hm
      obtain ⟨i, hi⟩ := maxWeight_eq_weight x.2.val
      exact ⟨i, hi.symm.trans hm⟩

/-- The actual eight-triangle quotient is a closed embedded subspace of the same native compact
core. -/
theorem isClosedEmbedding_boundaryLinkInclusion : IsClosedEmbedding boundaryLinkInclusion :=
  continuous_boundaryLinkInclusion.isClosedEmbedding boundaryLinkInclusion_injective

/-- The actual native cutoff locus has exactly the original eight-triangle quotient topology. -/
def boundaryLinkTruncationHomeomorph : BoundaryLink ≃ₜ TruncationLocus :=
  isClosedEmbedding_boundaryLinkInclusion.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_boundaryLinkInclusion)

/-- The actual cutoff locus in the same native compact core is the explicitly developed native
torus. -/
def truncationTorusHomeomorph : TruncationLocus ≃ₜ BoundaryTorus :=
  boundaryLinkTruncationHomeomorph.symm.trans boundaryLinkTorusHomeomorph

end TauCeti.FigureEight
