/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeInjective

/-!
# Actual topology of one native edge-tube sector

The native simplex homeomorphisms identify each actual tube with its closed
sector in the open plane image. These are the actual sector topologies needed
for the finite closed-map proof of the glued chart.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The native affine sector region is closed in the actual coordinate space. -/
theorem isClosed_edgeSectorRegion (n : Fin 6) : IsClosed (edgeSectorRegion n) := by
  change IsClosed {q | ∀ k, 0 ≤ edgeSectorRecoveredWeights n q k}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const
    ((continuous_apply k).comp (continuous_edgeSectorRecoveredWeights n))

/-- One native closed sector in the actual open edge-tube plane image. -/
def edgeTubePlaneSector (n : Fin 6) (δ l r : ℝ) : Set (edgeTubePlaneRegion δ l r) :=
  {q | q.val ∈ edgeSectorRegion n}

/-- Every actual sector is closed relative to the open plane image. -/
theorem isClosed_edgeTubePlaneSector (n : Fin 6) (δ l r : ℝ) :
    IsClosed (edgeTubePlaneSector n δ l r) :=
  (isClosed_edgeSectorRegion n).preimage continuous_subtypeVal

/-- The original ordered simplex representative of one actual closed tube-plane sector. -/
def edgeTubeSectorInverse (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (q : edgeTubePlaneSector n δ l r) : Convexity.StdSimplex ℝ (Fin 4) :=
  (edgeCycleStateSimplexHomeomorph c n).symm (edgeSectorSimplex c n ⟨q.val.val, q.property⟩)

/-- The actual native sector inverse has exactly the specified plane coordinates. -/
theorem edgeTubeSectorInverse_coordinates (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (q : edgeTubePlaneSector n δ l r) :
    edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) (edgeTubeSectorInverse c n δ l r
      q)).2 = q.val.val := by
  have he := (edgeCycleStateSimplexHomeomorph c n).apply_symm_apply (edgeSectorSimplex c n
    ⟨q.val.val, q.property⟩)
  change (faceStatePoint (edgeCycleState c n) (edgeTubeSectorInverse c n δ l r q)).2 = _ at he
  rw [he]
  exact edgeSectorSimplex_coordinates c n _

/-- The native inverse sector point lies in the original ordered simplex tube. -/
theorem edgeTubeSectorInverse_mem (c : Fin 2) (n : Fin 6) (δ l r : ℝ)
    (q : edgeTubePlaneSector n δ l r) : edgeTubeSectorInverse c n δ l r q ∈ edgeBaseTube δ l r := by
  apply (edgeCycleStateCoordinates_mem_iff c n δ l r _).mp
  rw [edgeTubeSectorInverse_coordinates]
  exact q.val.property

/-- The native inverse sector point depends continuously on the actual relative sector topology. -/
theorem continuous_edgeTubeSectorInverse (c : Fin 2) (n : Fin 6) (δ l r : ℝ) :
    Continuous (edgeTubeSectorInverse c n δ l r) :=
  (edgeCycleStateSimplexHomeomorph c n).symm.continuous.comp
    ((continuous_edgeSectorSimplex c n).comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk (fun q => q.property)))

/-- Each actual native tube is homeomorphic to its closed sector in the actual open plane region. -/
def edgeTubeSectorHomeomorph (c : Fin 2) (n : Fin 6) (δ l r : ℝ) :
    edgeBaseTube δ l r ≃ₜ edgeTubePlaneSector n δ l r where
  toFun z := ⟨⟨edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z.val).2,
    (edgeCycleStateCoordinates_mem_iff c n δ l r z.val).mpr z.property⟩,
    edgeSectorCoordinates_mem c n _⟩
  invFun q := ⟨edgeTubeSectorInverse c n δ l r q, edgeTubeSectorInverse_mem c n δ l r q⟩
  left_inv z := by
    apply Subtype.ext
    apply (edgeCycleStateSimplexHomeomorph c n).injective
    apply edgeSectorCoordinates_injective c n
    exact edgeTubeSectorInverse_coordinates c n δ l r _
  right_inv q := Subtype.ext (Subtype.ext (edgeTubeSectorInverse_coordinates c n δ l r q))
  continuous_toFun := (((continuous_edgeSectorCoordinates c n).comp
    ((edgeCycleStateSimplexHomeomorph c n).continuous.comp continuous_subtypeVal)).subtype_mk
      _).subtype_mk _
  continuous_invFun := (continuous_edgeTubeSectorInverse c n δ l r).subtype_mk _

/-- Projection of one actual tube onto the whole plane region is a closed map. -/
theorem isClosedMap_edgeTubeSector (c : Fin 2) (n : Fin 6) (δ l r : ℝ) :
    IsClosedMap (fun z : edgeBaseTube δ l r => (edgeTubeSectorHomeomorph c n δ l r z).val) :=
  (isClosed_edgeTubePlaneSector n δ l r).isClosedMap_subtypeVal.comp
    (edgeTubeSectorHomeomorph c n δ l r).isClosedMap

end TauCeti.FigureEight
