/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PlaneModel
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreBodyChart

/-!
# The genuine strict body chart in the common native half-space

Flattening the nested original body cutoff preserves its actual native affine
coordinates. Strict recovered-weight inequalities give the open target, whose
longitudinal coordinate remains above minus two.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual strict positive native body region as a subset of the original plane. -/
def strictBodyPlaneRegion : Set (ℝ × (Fin 2 → ℝ)) :=
  {q | ∀ k, 0 < edgeSectorRecoveredWeights 0 q k ∧ edgeSectorRecoveredWeights 0 q k < 3 / 4}

/-- Every strict native recovered-weight inequality defines an open body region. -/
theorem isOpen_strictBodyPlaneRegion : IsOpen strictBodyPlaneRegion := by
  have he : strictBodyPlaneRegion = ⋂ k : Fin 4,
      {q | 0 < edgeSectorRecoveredWeights 0 q k ∧ edgeSectorRecoveredWeights 0 q k < 3 / 4} := by
    ext q; simp [strictBodyPlaneRegion]
  rw [he]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const ((continuous_apply k).comp (continuous_edgeSectorRecoveredWeights
      0))).inter
      (isOpen_lt ((continuous_apply k).comp (continuous_edgeSectorRecoveredWeights 0))
        continuous_const)

/-- Flatten the actual nested body cutoff without changing any native coordinate. -/
def bodyCutoffFlattenHomeomorph : bodyCutoffPlaneRegion 0 ≃ₜ strictBodyPlaneRegion where
  toFun q := ⟨q.val.val, fun k => ⟨q.val.property k, q.property k⟩⟩
  invFun q := ⟨⟨q.val, fun k => (q.property k).1⟩, fun k => (q.property k).2⟩
  left_inv _q := rfl
  right_inv _q := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- The original endpoint-weight difference recovers the native longitudinal coordinate. -/
theorem edgeSectorRecoveredWeights_difference (n : Fin 6) (q : ℝ × (Fin 2 → ℝ)) :
    edgeSectorRecoveredWeights n q 0 - edgeSectorRecoveredWeights n q 1 = q.1 := by
  simp [edgeSectorRecoveredWeights]
  ring

/-- The genuine body target lies in the interior of the same native half-space. -/
theorem strictBodyPlaneRegion_height_pos (q : ℝ × (Fin 2 → ℝ)) (hq : q ∈ strictBodyPlaneRegion) :
    0 < q.1 + 2 := by
  have h0 := (hq 0).1
  have h1 := (hq 1).2
  have he := edgeSectorRecoveredWeights_difference 0 q
  linarith

/-- The actual compact-core body chart in the flattened original affine plane. -/
def coreBodyStrictPlaneHomeomorph (b : Bool) : CoreBody b ≃ₜ strictBodyPlaneRegion :=
  (coreBodyPlaneHomeomorph b).trans bodyCutoffFlattenHomeomorph

/-- The actual body chart into the common three-dimensional native half-space. -/
def coreBodyModelHomeomorph (b : Bool) : CoreBody b ≃ₜ planeModelRegion strictBodyPlaneRegion :=
  (coreBodyStrictPlaneHomeomorph b).trans
    (planeModelSubspaceHomeomorph strictBodyPlaneRegion strictBodyPlaneRegion_height_pos)

/-- Every point of the actual body coordinate image has strictly positive model height. -/
theorem coreBodyModel_height_pos (b : Bool) (q : CoreBody b) :
    0 < (coreBodyModelHomeomorph b q).val.val.2 :=
  planeModelRegion_height_pos _ strictBodyPlaneRegion_height_pos _

end TauCeti.FigureEight
