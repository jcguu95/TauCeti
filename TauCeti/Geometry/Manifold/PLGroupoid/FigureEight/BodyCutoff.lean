/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyChart
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCutoff

/-!
# Strict native cutoff in the actual original body charts

The original body chart recovers the same native simplex weights. Restricting
all recovered weights below three quarters therefore restricts exactly the
original radius, preserving the native affine coordinate formulas.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- A core point avoids its actual truncation locus exactly when its original radius is strict. -/
theorem core_not_mem_TruncationLocus_iff_radius_lt (q : CompactCore) :
    q ∉ TruncationLocus ↔ originalMaxWeight (coreOriginalInclusion q) < 3 / 4 := by
  constructor
  · intro hq
    exact lt_of_le_of_ne (originalMaxWeight_core_le q)
      (fun he => hq ((mem_TruncationLocus_iff_originalMaxWeight q).mpr he))
  · intro hq ht
    rw [(mem_TruncationLocus_iff_originalMaxWeight q).mp ht] at hq
    exact lt_irrefl _ hq

/-- The strict native cutoff inside one actual original body image. -/
def OriginalBodyCutoff (b : Bool) : Set (OriginalBody b) := {q | originalMaxWeight q.val < 3 / 4}

/-- The actual original body cutoff is open in its original quotient topology. -/
theorem isOpen_originalBodyCutoff (b : Bool) : IsOpen (OriginalBodyCutoff b) :=
  isOpen_lt (continuous_originalMaxWeight.comp continuous_subtypeVal) continuous_const

/-- The actual strict native weight cutoff in the affine body chart. -/
def bodyCutoffPlaneRegion (n : Fin 6) : Set (bodyPlaneRegion n) :=
  {q | ∀ k, edgeSectorRecoveredWeights n q.val k < 3 / 4}

/-- The strict body-chart weight inequalities define an actual open subset of the affine chart. -/
theorem isOpen_bodyCutoffPlaneRegion (n : Fin 6) : IsOpen (bodyCutoffPlaneRegion n) := by
  have he : bodyCutoffPlaneRegion n = ⋂ k : Fin 4, {q | edgeSectorRecoveredWeights n q.val k < 3 /
    4} := by
    ext q; simp [bodyCutoffPlaneRegion]
  rw [he]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    (((continuous_apply k).comp (continuous_edgeSectorRecoveredWeights n)).comp
      continuous_subtypeVal) continuous_const

/-- The body chart's strict inverse-weight cutoff is exactly the original native radial cutoff. -/
theorem originalBodyPlane_cutoff_iff (b : Bool) (q : OriginalBody b) :
    originalBodyPlaneHomeomorph b q ∈ bodyCutoffPlaneRegion 0 ↔ q ∈ OriginalBodyCutoff b := by
  let x := (originalBodyHomeomorph b).symm q
  have hq : Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x.val = q.val :=
    congrArg Subtype.val ((originalBodyHomeomorph b).apply_symm_apply q)
  change (∀ k, edgeSectorRecoveredWeights 0 (edgeSectorCoordinates 0 0 x.val.2) k < 3 / 4) ↔
    originalMaxWeight q.val < 3 / 4
  rw [edgeSectorCoordinates_recover, ← hq]
  change (∀ k, edgeSectorOrderedWeights 0 0 x.val.2 k < 3 / 4) ↔ maxWeight x.val.2 < 3 / 4
  constructor
  · intro hx
    apply maxWeight_lt
    intro i
    obtain ⟨k, rfl⟩ := (edgeSectorOrder_bijective 0 0).2 i
    exact hx k
  · intro hx k
    exact (weight_le_maxWeight x.val.2 (edgeSectorOrder 0 0 k)).trans_lt hx

/-- Restriction of the genuine original body chart to its actual strict native cutoff. -/
def originalBodyCutoffPlaneHomeomorph (b : Bool) : OriginalBodyCutoff b ≃ₜ bodyCutoffPlaneRegion 0
    where
  toFun q := ⟨originalBodyPlaneHomeomorph b q.val, (originalBodyPlane_cutoff_iff b q.val).mpr
    q.property⟩
  invFun q := ⟨(originalBodyPlaneHomeomorph b).symm q.val,
    (originalBodyPlane_cutoff_iff b _).mp (by rw [Homeomorph.apply_symm_apply]; exact q.property)⟩
  left_inv q := Subtype.ext ((originalBodyPlaneHomeomorph b).symm_apply_apply q.val)
  right_inv q := Subtype.ext ((originalBodyPlaneHomeomorph b).apply_symm_apply q.val)
  continuous_toFun := ((originalBodyPlaneHomeomorph b).continuous.comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((originalBodyPlaneHomeomorph b).symm.continuous.comp
    continuous_subtypeVal).subtype_mk _

end TauCeti.FigureEight
