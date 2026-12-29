/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceSectorTopology

/-!
# Actual original inherited-face tubes are open plane charts

Both native simplex tube sectors project by a closed quotient map onto their
exact open signed plane image. Its kernel is the unchanged original face
quotient kernel, giving a genuine coordinate homeomorphism on the actual
original open face tube.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The actual signed face-tube projection image is the union of its two native closed-sector
images. -/
theorem faceTubePlaneMap_image (δ : ℝ) (K : Set (FaceTubePieces δ)) :
    faceTubePlaneMap δ '' K = ⋃ b : Bool,
      (fun z : faceBaseTube δ => (faceTubeSectorHomeomorph b δ z).val) ''
        ((fun z : faceBaseTube δ => (⟨b, z⟩ : FaceTubePieces δ)) ⁻¹' K) := by
  ext q
  constructor
  · rintro ⟨⟨b, z⟩, hz, rfl⟩
    exact Set.mem_iUnion.mpr ⟨b, ⟨z, hz, rfl⟩⟩
  · intro h
    obtain ⟨b, z, hz, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨b, z⟩, hz, rfl⟩

/-- The two actual native original face sectors give a closed map onto their signed open image. -/
theorem isClosedMap_faceTubePlaneMap (δ : ℝ) : IsClosedMap (faceTubePlaneMap δ) := by
  intro K hK
  rw [faceTubePlaneMap_image δ]
  apply isClosed_iUnion_of_finite
  intro b
  exact isClosedMap_faceTubeSector b δ _ (hK.preimage
    (continuous_sigmaMk (σ := fun _ : Bool => faceBaseTube δ) (i := b)))

/-- The actual native signed face-tube projection has the quotient topology of its true open plane
image. -/
theorem isQuotientMap_faceTubePlaneMap (δ : ℝ) : IsQuotientMap (faceTubePlaneMap δ) :=
  (isClosedMap_faceTubePlaneMap δ).isQuotientMap (continuous_faceTubePlaneMap δ)
    (faceTubePlaneMap_surjective δ)

/-- The unchanged original-kernel face-tube quotient maps bijectively onto the true signed open
plane image. -/
theorem faceTubeQuotientPlaneMap_bijective (f : Fin 4) (δ : ℝ) :
    Function.Bijective (faceTubeQuotientPlaneMap f δ) := by
  constructor
  · intro x y h
    exact faceTubeQuotientCoordinates_injective f δ (congrArg Subtype.val h)
  · exact faceTubeQuotientPlaneMap_surjective f δ

/-- The actual original-kernel face-tube quotient is homeomorphic to its exact signed open
coordinate image. -/
def faceTubeQuotientHomeomorph (f : Fin 4) (δ : ℝ) :
    FaceTubeQuotient f δ ≃ₜ faceTubePlaneRegion δ where
  toEquiv := Equiv.ofBijective (faceTubeQuotientPlaneMap f δ) (faceTubeQuotientPlaneMap_bijective f
    δ)
  continuous_toFun := (continuous_faceTubeQuotientCoordinates f δ).subtype_mk _
  continuous_invFun := by
    let e := Equiv.ofBijective (faceTubeQuotientPlaneMap f δ) (faceTubeQuotientPlaneMap_bijective f
      δ)
    apply (isQuotientMap_faceTubePlaneMap δ).continuous_iff.mpr
    have hc : Continuous (fun x : FaceTubePieces δ => Quotient.mk (faceTubeSetoid f δ) x) :=
      continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

/-- A genuine coordinate homeomorphism on the actual original inherited-face tube. -/
def originalFaceTubePlaneHomeomorph (f : Fin 4) (δ : ℝ) :
    OriginalFaceTube f δ ≃ₜ faceTubePlaneRegion δ :=
  (originalFaceTubeHomeomorph f δ).symm.trans (faceTubeQuotientHomeomorph f δ)

end TauCeti.FigureEight
