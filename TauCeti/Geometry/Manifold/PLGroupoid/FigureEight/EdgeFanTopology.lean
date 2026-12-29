/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeFanQuotient

/-!
# Quotient topology of the six-orthant fan

Each closed orthant embeds as a closed plane cone. Their finite union therefore
makes the actual cyclic-ray unfolding a closed quotient map. The resulting
homeomorphism retains the original six orthants and their prescribed generators.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The native transverse orthant is closed in the actual coordinate plane. -/
theorem isClosed_edgeOrthant : IsClosed {x : Fin 2 → ℝ | ∀ k, 0 ≤ x k} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)

/-- Each unfolded closed native sector is a closed map into the plane. -/
theorem isClosedMap_edgeFanSector (n : Fin 6) :
    IsClosedMap (fun x : EdgeOrthant => edgeFanLinearMap n x.val) :=
  (edgeFanLinearHomeomorph n).isClosedMap.comp isClosed_edgeOrthant.isClosedMap_subtypeVal

/-- The actual six-orthant unfolding is continuous before taking its native quotient. -/
theorem continuous_edgeFanPieceMap : Continuous edgeFanPieceMap := by
  apply continuous_pi
  intro k
  have hr : Continuous (fun x : EdgeFanPieces => edgeFanRay x.1 k) :=
    (continuous_of_discreteTopology : Continuous (fun n : Fin 6 => edgeFanRay n k)).comp
      continuous_fst
  have hs : Continuous (fun x : EdgeFanPieces => edgeFanRay (x.1 + 1) k) :=
    (continuous_of_discreteTopology : Continuous (fun n : Fin 6 => edgeFanRay (n + 1) k)).comp
      continuous_fst
  exact (((continuous_apply 0).comp (continuous_subtypeVal.comp continuous_snd)).mul hr).add
    (((continuous_apply 1).comp (continuous_subtypeVal.comp continuous_snd)).mul hs)

/-- The image of any native fan subset is the finite union of its six actual sector images. -/
theorem edgeFanPieceMap_image (K : Set EdgeFanPieces) :
    edgeFanPieceMap '' K = ⋃ n : Fin 6,
      (fun x : EdgeOrthant => edgeFanLinearMap n x.val) '' ((fun x : EdgeOrthant => (n, x)) ⁻¹' K)
        := by
  ext y
  constructor
  · rintro ⟨⟨n, x⟩, hx, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, ⟨x, hx, rfl⟩⟩
  · intro h
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(n, x), hx, rfl⟩

/-- The six actual closed-cone unfoldings form a closed native quotient map. -/
theorem isClosedMap_edgeFanPieceMap : IsClosedMap edgeFanPieceMap := by
  intro K hK
  rw [edgeFanPieceMap_image]
  apply isClosed_iUnion_of_finite
  intro n
  exact isClosedMap_edgeFanSector n _ (hK.preimage (continuous_const.prodMk continuous_id))

/-- The actual six-orthant unfolding has the coordinate-plane quotient topology. -/
theorem isQuotientMap_edgeFanPieceMap : IsQuotientMap edgeFanPieceMap :=
  isClosedMap_edgeFanPieceMap.isQuotientMap continuous_edgeFanPieceMap edgeFanPieceMap_surjective

/-- Plane unfolding of the quotient by the actual six native ray generators. -/
def edgeFanQuotientMap : EdgeFanQuotient → Fin 2 → ℝ :=
  Quotient.lift edgeFanPieceMap (fun _ _ h => edgeFanPieceMap_sound h)

/-- The actual cyclic-ray quotient unfolds bijectively onto the coordinate plane. -/
theorem edgeFanQuotientMap_bijective : Function.Bijective edgeFanQuotientMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h _ =>
      induction y using Quotient.inductionOn with
      | h _ =>
        intro h
        exact Quotient.sound (edgeFanPieceMap_complete h)
  · intro y
    obtain ⟨x, rfl⟩ := edgeFanPieceMap_surjective y
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The native fan quotient is genuinely homeomorphic to the unfolded plane. -/
def edgeFanQuotientHomeomorph : EdgeFanQuotient ≃ₜ (Fin 2 → ℝ) where
  toEquiv := Equiv.ofBijective edgeFanQuotientMap edgeFanQuotientMap_bijective
  continuous_toFun := continuous_edgeFanPieceMap.quotient_lift _
  continuous_invFun := by
    let e := Equiv.ofBijective edgeFanQuotientMap edgeFanQuotientMap_bijective
    apply isQuotientMap_edgeFanPieceMap.continuous_iff.mpr
    have hc : Continuous (fun x : EdgeFanPieces => Quotient.mk
        (Relation.EqvGen.setoid EdgeFanSeam) x) := continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

end TauCeti.FigureEight
