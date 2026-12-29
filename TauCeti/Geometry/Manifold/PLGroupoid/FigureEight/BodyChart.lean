/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyCoordinates

/-!
# Actual original simplex-interior coordinate charts

The two genuine simplex-interior images in the original face quotient have
native affine plane charts. Their tetrahedron tags are retained in the original
source; all coordinates are computed from the same native simplex weights.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Forgetting the fixed tetrahedron tag identifies an actual body stratum with its native positive
simplex. -/
def originalBodyPiecesSimplexHomeomorph (b : Bool) : originalBodyPieces b ≃ₜ positiveTetrahedron
    where
  toFun x := ⟨x.val.2, x.property.2⟩
  invFun x := ⟨(b, x.val), Set.mem_singleton b, x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact x.property.1.symm
    · rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _

/-- A genuine native affine coordinate chart on one actual open body image in the unchanged original
quotient. -/
def originalBodyPlaneHomeomorph (b : Bool) : OriginalBody b ≃ₜ bodyPlaneRegion 0 :=
  (originalBodyHomeomorph b).symm.trans
    ((originalBodyPiecesSimplexHomeomorph b).trans (positiveSimplexPlaneHomeomorph 0 0))

/-- Every actual positive simplex representative belongs to its original body chart source. -/
theorem originalBody_chart_cover (b : Bool) (x : positiveTetrahedron) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (b, x.val) ∈ OriginalBody b :=
  (originalQuotient_mk_mem_body_iff b (b, x.val)).mpr ⟨Set.mem_singleton b, x.property⟩

end TauCeti.FigureEight
