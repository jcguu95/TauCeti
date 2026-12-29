/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeSectorTopology

/-!
# Actual original edge tubes are open three-dimensional charts

The six native simplex sectors project by a closed quotient map onto their exact
open plane region. Its kernel is the unchanged original face quotient kernel.
The resulting homeomorphism gives a chart on the actual original open tube;
compact cutoff restrictions and PL transition compatibility remain separate.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The actual tube-plane image of a set is the finite union of its native sector images. -/
theorem edgeTubePlaneMap_image (c : Fin 2) (δ l r : ℝ) (K : Set (EdgeTubePieces δ l r)) :
    edgeTubePlaneMap c δ l r '' K = ⋃ n : Fin 6,
      (fun z : edgeBaseTube δ l r => (edgeTubeSectorHomeomorph c n δ l r z).val) ''
        ((fun z : edgeBaseTube δ l r => (⟨n, z⟩ : EdgeTubePieces δ l r)) ⁻¹' K) := by
  ext q
  constructor
  · rintro ⟨⟨n, z⟩, hz, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, ⟨z, hz, rfl⟩⟩
  · intro h
    obtain ⟨n, z, hz, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨n, z⟩, hz, rfl⟩

/-- The six actual native simplex sectors give a closed map onto their open plane image. -/
theorem isClosedMap_edgeTubePlaneMap (c : Fin 2) (δ l r : ℝ) :
    IsClosedMap (edgeTubePlaneMap c δ l r) := by
  intro K hK
  rw [edgeTubePlaneMap_image]
  apply isClosed_iUnion_of_finite
  intro n
  exact isClosedMap_edgeTubeSector c n δ l r _ (hK.preimage continuous_sigmaMk)

/-- The actual native tube-to-plane map has the quotient topology of the open plane image. -/
theorem isQuotientMap_edgeTubePlaneMap (c : Fin 2) (δ l r : ℝ) :
    IsQuotientMap (edgeTubePlaneMap c δ l r) :=
  (isClosedMap_edgeTubePlaneMap c δ l r).isQuotientMap (continuous_edgeTubePlaneMap c δ l r)
    (edgeTubePlaneMap_surjective c δ l r)

/-- The unchanged original-kernel tube quotient maps bijectively onto the actual open plane image.
-/
theorem edgeTubeQuotientPlaneMap_bijective (c : Fin 2) (δ l r : ℝ) :
    Function.Bijective (edgeTubeQuotientPlaneMap c δ l r) := by
  constructor
  · intro x y h
    exact edgeTubeQuotientCoordinates_injective c δ l r (congrArg Subtype.val h)
  · exact edgeTubeQuotientPlaneMap_surjective c δ l r

/-- The actual original-kernel tube quotient is homeomorphic to its exact open plane coordinate
region. -/
def edgeTubeQuotientHomeomorph (c : Fin 2) (δ l r : ℝ) :
    EdgeTubeQuotient c δ l r ≃ₜ edgeTubePlaneRegion δ l r where
  toEquiv := Equiv.ofBijective (edgeTubeQuotientPlaneMap c δ l r)
    (edgeTubeQuotientPlaneMap_bijective c δ l r)
  continuous_toFun := (continuous_edgeTubeQuotientCoordinates c δ l r).subtype_mk _
  continuous_invFun := by
    let e := Equiv.ofBijective (edgeTubeQuotientPlaneMap c δ l r)
      (edgeTubeQuotientPlaneMap_bijective c δ l r)
    apply (isQuotientMap_edgeTubePlaneMap c δ l r).continuous_iff.mpr
    have hc : Continuous (fun x : EdgeTubePieces δ l r => Quotient.mk (edgeTubeSetoid c δ l r) x) :=
      continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

/-- A genuine native coordinate chart on the actual open tube in the unchanged original quotient. -/
def originalEdgeTubePlaneHomeomorph (c : Fin 2) (δ l r : ℝ) :
    OriginalEdgeTube c δ l r ≃ₜ edgeTubePlaneRegion δ l r :=
  (originalEdgeTubeHomeomorph c δ l r).symm.trans (edgeTubeQuotientHomeomorph c δ l r)

end TauCeti.FigureEight
