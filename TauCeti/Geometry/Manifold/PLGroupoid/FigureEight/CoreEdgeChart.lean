/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeCutoff

/-!
# Actual edge charts on the native compact-core interior

The original compact-core inclusion is an embedding. On a tube strictly inside
the cutoff it identifies the actual core open source with the same original
open tube, retaining its native plane chart and its actual topology.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The original native inclusion is a homeomorphism between the genuine core and original tube
sources. -/
def coreEdgeTubeHomeomorph (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) :
    CoreEdgeTube c δ l r ≃ₜ OriginalEdgeTube c δ l r where
  toEquiv := Equiv.ofBijective (coreEdgeTubeMap c δ l r) (coreEdgeTubeMap_bijective c δ l r hl hr)
  continuous_toFun := continuous_coreEdgeTubeMap c δ l r
  continuous_invFun := by
    let e := Equiv.ofBijective (coreEdgeTubeMap c δ l r) (coreEdgeTubeMap_bijective c δ l r hl hr)
    have hc : Continuous (fun q : OriginalEdgeTube c δ l r => (e.symm q).val) := by
      apply isClosedEmbedding_coreOriginalInclusion.toIsEmbedding.continuous_iff.mpr
      have he (q : OriginalEdgeTube c δ l r) : coreOriginalInclusion (e.symm q).val = q.val :=
        congrArg Subtype.val (e.apply_symm_apply q)
      convert (continuous_subtypeVal : Continuous (fun q : OriginalEdgeTube c δ l r => q.val)) using
        1
      funext q
      exact he q
    change Continuous (fun q => (⟨(e.symm q).val, (e.symm q).property⟩ : CoreEdgeTube c δ l r))
    exact hc.subtype_mk _

/-- A native plane chart on the actual open compact-core tube, using the unchanged original
coordinates. -/
def coreEdgePlaneHomeomorph (c : Fin 2) (δ l r : ℝ)
    (hl : -(1 / 2) < l) (hr : r < 1 / 2) :
    CoreEdgeTube c δ l r ≃ₜ edgeTubePlaneRegion δ l r :=
  (coreEdgeTubeHomeomorph c δ l r hl hr).trans (originalEdgeTubePlaneHomeomorph c δ l r)

end TauCeti.FigureEight
