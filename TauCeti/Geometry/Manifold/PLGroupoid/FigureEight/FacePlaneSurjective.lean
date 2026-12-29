/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FacePlaneRegion

/-!
# Actual original representatives for the signed face-seam plane image

Every point of the explicit open signed-coordinate region has an actual native
simplex representative. The sign of its normal coordinate chooses one of the
two original tetrahedra, using exactly the same prescribed face states.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual native reconstructed simplex has exactly the desired signed coordinates in its closed
half-space. -/
theorem faceTubePlaneSimplex_coordinates (δ : ℝ) (b : Bool) (q : faceTubePlaneRegion δ)
    (hb : if b then q.val.1 ≤ 0 else 0 ≤ q.val.1) :
    faceTubeCoordinates δ ⟨b, ⟨faceTubePlaneSimplex δ q, faceTubePlaneSimplex_mem δ q⟩⟩ = q.val :=
      by
  apply Prod.ext
  · cases b
    · change (faceTubePlaneSimplex δ q).weights 3 = q.val.1
      rw [faceTubePlaneSimplex_weights]
      exact abs_of_nonneg hb
    · change -(faceTubePlaneSimplex δ q).weights 3 = q.val.1
      rw [faceTubePlaneSimplex_weights]
      change -|q.val.1| = q.val.1
      rw [abs_of_nonpos hb, neg_neg]
  · funext k
    fin_cases k <;> simp [faceTubeCoordinates, faceTubePlaneSimplex_weights,
      faceTubeRecoveredWeights]

/-- The actual native signed face-tube pieces map into their exact open plane region. -/
def faceTubePlaneMap (δ : ℝ) (x : FaceTubePieces δ) : faceTubePlaneRegion δ :=
  ⟨faceTubeCoordinates δ x, faceTubeCoordinates_mem δ x⟩

/-- Every signed plane-region point has an actual native original face-tube representative. -/
theorem faceTubePlaneMap_surjective (δ : ℝ) : Function.Surjective (faceTubePlaneMap δ) := by
  intro q
  by_cases hq : q.val.1 < 0
  · exact ⟨⟨true, ⟨faceTubePlaneSimplex δ q, faceTubePlaneSimplex_mem δ q⟩⟩,
      Subtype.ext (faceTubePlaneSimplex_coordinates δ true q hq.le)⟩
  · exact ⟨⟨false, ⟨faceTubePlaneSimplex δ q, faceTubePlaneSimplex_mem δ q⟩⟩,
      Subtype.ext (faceTubePlaneSimplex_coordinates δ false q (le_of_not_gt hq))⟩

/-- The exact coordinate image of all actual native face-tube pieces is the explicit open plane
region. -/
theorem range_faceTubeCoordinates (δ : ℝ) : Set.range (faceTubeCoordinates δ) = faceTubePlaneRegion
    δ := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact faceTubeCoordinates_mem δ x
  · intro hq
    obtain ⟨x, hx⟩ := faceTubePlaneMap_surjective δ ⟨q, hq⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The actual native signed face-tube projection is continuous into its true open image. -/
theorem continuous_faceTubePlaneMap (δ : ℝ) : Continuous (faceTubePlaneMap δ) :=
  (continuous_faceTubeCoordinates δ).subtype_mk _

/-- The unchanged original-kernel face-tube quotient projects onto its actual signed plane region.
-/
def faceTubeQuotientPlaneMap (f : Fin 4) (δ : ℝ) (q : FaceTubeQuotient f δ) : faceTubePlaneRegion δ
    :=
  ⟨faceTubeQuotientCoordinates f δ q, faceTubeQuotientCoordinates_mem f δ q⟩

/-- The unchanged original-kernel face-tube quotient reaches every point of its actual signed open
plane region. -/
theorem faceTubeQuotientPlaneMap_surjective (f : Fin 4) (δ : ℝ) :
    Function.Surjective (faceTubeQuotientPlaneMap f δ) := by
  intro q
  obtain ⟨x, hx⟩ := faceTubePlaneMap_surjective δ q
  exact ⟨Quotient.mk _ x, hx⟩

end TauCeti.FigureEight
