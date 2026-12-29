/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FacePlaneSurjective

/-!
# Actual closed half-space topology of each original face-tube piece

Each native simplex tube is homeomorphic to its actual closed half-space in
the open signed plane region. Both native projections are closed maps, with
continuous inverses recovering exactly the original native simplex weights.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual signed closed half-space of one original face-tube piece. -/
def faceTubePlaneSector (b : Bool) (δ : ℝ) : Set (faceTubePlaneRegion δ) :=
  {q | if b then q.val.1 ≤ 0 else 0 ≤ q.val.1}

/-- Each native signed half-space is closed in the actual open face-plane region. -/
theorem isClosed_faceTubePlaneSector (b : Bool) (δ : ℝ) : IsClosed (faceTubePlaneSector b δ) := by
  cases b
  · exact isClosed_le continuous_const (continuous_fst.comp continuous_subtypeVal)
  · exact isClosed_le (continuous_fst.comp continuous_subtypeVal) continuous_const

/-- Each actual native face-tube piece is homeomorphic to its closed half-space in the true open
plane region. -/
def faceTubeSectorHomeomorph (b : Bool) (δ : ℝ) :
    faceBaseTube δ ≃ₜ faceTubePlaneSector b δ where
  toFun z := ⟨faceTubePlaneMap δ ⟨b, z⟩, by
    cases b
    · exact z.val.weights_nonneg 3
    · exact neg_nonpos.mpr (z.val.weights_nonneg 3)⟩
  invFun q := ⟨faceTubePlaneSimplex δ q.val, faceTubePlaneSimplex_mem δ q.val⟩
  left_inv z := by
    apply Subtype.ext
    apply Convexity.StdSimplex.ext
    ext k
    rw [faceTubePlaneSimplex_weights]
    change faceTubeRecoveredWeights (faceTubeCoordinates δ ⟨b, z⟩) k = z.val.weights k
    rw [faceTubeCoordinates_recover]
  right_inv q := Subtype.ext (Subtype.ext (faceTubePlaneSimplex_coordinates δ b q.val q.property))
  continuous_toFun := ((continuous_faceTubePlaneMap δ).comp
    (continuous_sigmaMk (σ := fun _ : Bool => faceBaseTube δ) (i := b))).subtype_mk _
  continuous_invFun := ((continuous_faceTubePlaneSimplex δ).comp continuous_subtypeVal).subtype_mk _

/-- Each actual native face-tube projection is a closed map into the whole signed open plane region.
-/
theorem isClosedMap_faceTubeSector (b : Bool) (δ : ℝ) :
    IsClosedMap (fun z : faceBaseTube δ => (faceTubeSectorHomeomorph b δ z).val) :=
  (isClosed_faceTubePlaneSector b δ).isClosedMap_subtypeVal.comp (faceTubeSectorHomeomorph b
    δ).isClosedMap

end TauCeti.FigureEight
