/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EndRadius
public import Mathlib.Topology.Order.Compact

/-!
# Cofinal compact cutoffs of the same original deleted quotient

The radius sublevels are images of actual compact native cutoff tetrahedra.
Every compact subset of the deleted original quotient lies in one such cutoff
strictly below the ideal-vertex radius.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual compact original radius sublevel in the same original deleted-vertex quotient. -/
def OriginalCompactCutoff (c : ℝ) : Set OriginalDeletedQuotient :=
  {q | originalMaxWeight q.val ≤ c}

/-- The original native simplex with all original barycentric weights bounded by the same cutoff. -/
def radiusCutoffTetrahedron (c : ℝ) : Set (Convexity.StdSimplex ℝ (Fin 4)) :=
  {x | maxWeight x ≤ c}

/-- The actual original cutoff tetrahedron is closed in its native compact simplex. -/
theorem isClosed_radiusCutoffTetrahedron (c : ℝ) : IsClosed (radiusCutoffTetrahedron c) :=
  isClosed_le continuous_maxWeight continuous_const

/-- The actual original cutoff tetrahedron is compact in its native topology. -/
instance (c : ℝ) : CompactSpace (radiusCutoffTetrahedron c) :=
  isCompact_iff_compactSpace.mp (isClosed_radiusCutoffTetrahedron c).isCompact

/-- A native cutoff strictly below the ideal-vertex radius belongs to the same deleted simplex. -/
def radiusCutoffDeleted (c : ℝ) (hc : c < 1) (x : radiusCutoffTetrahedron c) : deletedTetrahedron :=
  ⟨x.val, fun i => (weight_le_maxWeight x.val i).trans_lt (x.property.trans_lt hc)⟩

/-- The actual cutoff inclusion in the same deleted native simplex is continuous. -/
theorem continuous_radiusCutoffDeleted (c : ℝ) (hc : c < 1) :
    Continuous (radiusCutoffDeleted c hc) := continuous_subtypeVal.subtype_mk _

/-- The compact native cutoff map uses precisely the same original face quotient and deleted target.
-/
def radiusCutoffOriginalMap (c : ℝ) (hc : c < 1)
    (x : Bool × radiusCutoffTetrahedron c) : OriginalDeletedQuotient :=
  deletedQuotientHomeomorph (Quotient.mk (Relation.EqvGen.setoid DeletedFaceIdentification)
    (x.1, radiusCutoffDeleted c hc x.2))

/-- The compact cutoff map is continuous on the actual two native cutoff tetrahedra. -/
theorem continuous_radiusCutoffOriginalMap (c : ℝ) (hc : c < 1) :
    Continuous (radiusCutoffOriginalMap c hc) :=
  deletedQuotientHomeomorph.continuous.comp (continuous_quot_mk.comp
    (continuous_fst.prodMk ((continuous_radiusCutoffDeleted c hc).comp continuous_snd)))

/-- The exact image of the actual native cutoff is the original deleted-quotient radius sublevel. -/
theorem range_radiusCutoffOriginalMap (c : ℝ) (hc : c < 1) :
    Set.range (radiusCutoffOriginalMap c hc) = OriginalCompactCutoff c := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact x.2.property
  · intro hq
    obtain ⟨x, hx⟩ := Quotient.mk_surjective q.val
    have hm : maxWeight x.2 ≤ c := by
      change originalMaxWeight q.val ≤ c at hq
      rw [← hx, originalMaxWeight_mk] at hq
      exact hq
    refine ⟨(x.1, ⟨x.2, hm⟩), ?_⟩
    apply Subtype.ext
    exact hx

/-- Every original radius cutoff strictly below the ideal vertex is genuinely compact in the actual
deleted quotient. -/
theorem isCompact_originalCompactCutoff (c : ℝ) (hc : c < 1) : IsCompact (OriginalCompactCutoff c)
    := by
  rw [← range_radiusCutoffOriginalMap c hc]
  exact isCompact_range (continuous_radiusCutoffOriginalMap c hc)

/-- The actual compact cutoffs are cofinal among compact subsets of the same original deleted
quotient. -/
theorem originalCompactCutoff_cofinal (K : Set OriginalDeletedQuotient) (hK : IsCompact K) :
    ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧ K ⊆ OriginalCompactCutoff c := by
  by_cases hn : K.Nonempty
  · obtain ⟨x, _, hm⟩ := hK.exists_isMaxOn hn
      (continuous_originalMaxWeight.comp continuous_subtypeVal).continuousOn
    obtain ⟨c, hc0, hc1⟩ := exists_between (max_lt (by norm_num : (1 / 2 : ℝ) < 1)
      (originalMaxWeight_deleted_lt x))
    refine ⟨c, (le_max_left _ _).trans_lt hc0, hc1, ?_⟩
    intro q hq
    exact (hm hq).trans ((le_max_right _ _).trans hc0.le)
  · refine ⟨3 / 4, by norm_num, by norm_num, ?_⟩
    exact (Set.not_nonempty_iff_eq_empty.mp hn) ▸ Set.empty_subset _

end TauCeti.FigureEight
