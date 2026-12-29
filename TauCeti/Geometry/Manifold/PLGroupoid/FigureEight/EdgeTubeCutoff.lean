/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeHomeomorph
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreCutoff

/-!
# Native edge tubes inside the actual strict compact-core cutoff

For longitudinal intervals strictly inside one half and a transverse bound
below three quarters, every point of an actual edge tube has all native
simplex weights below the original compact-core cutoff. This identifies the
actual core chart source through the original inclusion.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Suitable native tube bounds place the entire original ordered simplex tube in the strict core.
-/
theorem edgeBaseTube_mem_openCore (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (z : edgeBaseTube δ l r) :
    z.val ∈ openCoreTetrahedron := by
  have hδ : δ < 3 / 4 := (edgeBaseTube_radius_lt_half δ l r z).trans (by norm_num)
  have hs : z.val.weights 0 + z.val.weights 1 + z.val.weights 2 + z.val.weights 3 = 1 := by
    simpa only [Fin.sum_univ_four] using z.val.total_of_fintype
  have h2 := z.val.weights_nonneg 2
  have h3 := z.val.weights_nonneg 3
  have ht := z.property.2.2.1
  have hlu := z.property.2.2.2.1
  have hur := z.property.2.2.2.2
  intro i
  fin_cases i
  · change z.val.weights 0 < 3 / 4; linarith
  · change z.val.weights 1 < 3 / 4; linarith
  · change z.val.weights 2 < 3 / 4; linarith
  · change z.val.weights 3 < 3 / 4; linarith

/-- Actual native cycle states retain the strict original compact-core cutoff. -/
theorem edgeCycleState_mem_openCore (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (z : edgeBaseTube δ l r) :
    (faceStatePoint (edgeCycleState c n) z.val).2 ∈ openCoreTetrahedron := by
  intro i
  obtain ⟨k, rfl⟩ := (edgeCycleState c n).2.surjective i
  rw [faceStatePoint_weights]
  exact edgeBaseTube_mem_openCore δ l r hl hr z k

/-- Every point of the actual original open tube lies strictly below the native cutoff. -/
theorem originalEdgeTube_radius_lt (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (q : OriginalEdgeTube c δ l r) :
    originalMaxWeight q.val < 3 / 4 := by
  obtain ⟨⟨n, z⟩, hq⟩ := q.property
  rw [← hq]
  change maxWeight (faceStatePoint (edgeCycleState c n) z.val).2 < 3 / 4
  exact maxWeight_lt _ _ (edgeCycleState_mem_openCore c n δ l r hl hr z)

/-- The actual open edge-tube source in the same compact core. -/
def CoreEdgeTube (c : Fin 2) (δ l r : ℝ) : Set CompactCore :=
  coreOriginalInclusion ⁻¹' OriginalEdgeTube c δ l r

/-- The actual compact-core edge-tube source is open in the native core topology. -/
theorem isOpen_coreEdgeTube (c : Fin 2) (δ l r : ℝ) :
    IsOpen (CoreEdgeTube c δ l r) :=
  (isOpen_originalEdgeTube c δ l r).preimage continuous_coreOriginalInclusion

/-- The original core inclusion maps the actual edge-tube source to the same original open tube. -/
def coreEdgeTubeMap (c : Fin 2) (δ l r : ℝ) (q : CoreEdgeTube c δ l r) : OriginalEdgeTube c δ l r :=
  ⟨coreOriginalInclusion q.val, q.property⟩

/-- The actual native core inclusion is bijective between the two genuine tube sources. -/
theorem coreEdgeTubeMap_bijective (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) :
    Function.Bijective (coreEdgeTubeMap c δ l r) := by
  constructor
  · intro x y h
    exact Subtype.ext (coreOriginalInclusion_injective (congrArg Subtype.val h))
  · intro q
    have hq : q.val ∈ Set.range coreOriginalInclusion := by
      rw [range_coreOriginalInclusion]
      exact (originalEdgeTube_radius_lt c δ l r hl hr q).le
    obtain ⟨x, hx⟩ := hq
    exact ⟨⟨x, by change coreOriginalInclusion x ∈ OriginalEdgeTube c δ l r; rw [hx]; exact
      q.property⟩,
      Subtype.ext hx⟩

/-- The actual native core-to-original tube comparison is continuous. -/
theorem continuous_coreEdgeTubeMap (c : Fin 2) (δ l r : ℝ) :
    Continuous (coreEdgeTubeMap c δ l r) :=
  (continuous_coreOriginalInclusion.comp continuous_subtypeVal).subtype_mk _

/-- Native core tube sources avoid the actual truncation locus. -/
theorem coreEdgeTube_not_mem_TruncationLocus (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) (q : CoreEdgeTube c δ l r) :
    q.val ∉ TruncationLocus := by
  intro hq
  have he := (mem_TruncationLocus_iff_originalMaxWeight q.val).mp hq
  have hb := originalEdgeTube_radius_lt c δ l r hl hr (coreEdgeTubeMap c δ l r q)
  change originalMaxWeight (coreOriginalInclusion q.val) < 3 / 4 at hb
  rw [he] at hb
  exact lt_irrefl _ hb

end TauCeti.FigureEight
