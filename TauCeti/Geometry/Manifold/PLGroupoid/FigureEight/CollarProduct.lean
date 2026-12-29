/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TriangleNormalize
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Collar
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Product coordinates for the actual boundary-side quotient

The original native boundary-piece quotient map is proper. Its product with the
original vertex-weight interval is therefore a quotient map, giving the genuine
quotient-topology comparison used for the native vertex-cone collar.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The original native boundary quotient is Hausdorff by its actual torus homeomorphism. -/
instance : T2Space BoundaryLink := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  exact boundaryLinkTorusHomeomorph.symm.t2Space

/-- The original radial interval times the actual eight native boundary triangles. -/
abbrev CollarPieces := VertexLevel × BoundaryPieces

/-- The prescribed boundary-side gluing retains the same original radial level. -/
inductive CollarFaceIdentification : CollarPieces → CollarPieces → Prop
  | glue (t : VertexLevel) (x y : BoundaryPieces) (h : BoundaryFaceIdentification x y) :
      CollarFaceIdentification (t, x) (t, y)

/-- The actual boundary-side gluing in radial product coordinates. -/
abbrev CollarQuotient := Quotient (Relation.EqvGen.setoid CollarFaceIdentification)

/-- Radial product equivalence retains the level and exactly the original boundary equivalence. -/
theorem collarFaceIdentification_eqvGen_iff (x y : CollarPieces) :
    Relation.EqvGen CollarFaceIdentification x y ↔
      x.1 = y.1 ∧ Relation.EqvGen BoundaryFaceIdentification x.2 y.2 := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      cases h with
      | glue _ _ _ h => exact ⟨rfl, Relation.EqvGen.rel _ _ h⟩
    | refl => exact ⟨rfl, Relation.EqvGen.refl _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ihxy ihyz =>
      exact ⟨ihxy.1.trans ihyz.1, Relation.EqvGen.trans _ _ _ ihxy.2 ihyz.2⟩
  · rcases x with ⟨s, x⟩
    rcases y with ⟨t, y⟩
    rintro ⟨rfl, h⟩
    change Relation.EqvGen BoundaryFaceIdentification x y at h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ (CollarFaceIdentification.glue s x y h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

/-- Radial product coordinates followed by the actual original boundary-side quotient. -/
def collarPieceMap (x : CollarPieces) : VertexLevel × BoundaryLink := (x.1, Quotient.mk
    (Relation.EqvGen.setoid BoundaryFaceIdentification) x.2)

/-- The original boundary quotient remains a quotient map after taking the radial product. -/
theorem isQuotientMap_collarPieceMap : IsQuotientMap collarPieceMap := by
  let q : BoundaryPieces → BoundaryLink := Quotient.mk (Relation.EqvGen.setoid
    BoundaryFaceIdentification)
  have hc : Continuous q := continuous_quot_mk
  have hq : IsProperMap q := Continuous.isProperMap (X := BoundaryPieces) (Y := BoundaryLink) hc
  have hp : IsProperMap (Prod.map (id : VertexLevel → VertexLevel) q) := isProperMap_id.prodMap hq
  apply hp.isClosedMap.isQuotientMap hp.continuous
  rintro ⟨t, q⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact ⟨(t, x), rfl⟩

/-- The original radial product map is constant on every actual prescribed boundary-side path. -/
theorem collarPieceMap_sound {x y : CollarPieces}
    (h : Relation.EqvGen CollarFaceIdentification x y) : collarPieceMap x = collarPieceMap y := by
  obtain ⟨ht, hb⟩ := (collarFaceIdentification_eqvGen_iff x y).mp h
  apply Prod.ext
  · exact ht
  · exact Quotient.sound hb

/-- The native radial quotient maps to the interval times the actual boundary quotient. -/
def collarQuotientMap : CollarQuotient → VertexLevel × BoundaryLink :=
  Quotient.lift collarPieceMap (fun _ _ h => collarPieceMap_sound h)

/-- The actual radial product quotient map is bijective. -/
theorem collarQuotientMap_bijective : Function.Bijective collarQuotientMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        intro h
        change collarPieceMap x = collarPieceMap y at h
        have ht : x.1 = y.1 := congrArg (fun p : VertexLevel × BoundaryLink => p.1) h
        have hb : Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) x.2 =
            Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) y.2 := congrArg (fun p :
              VertexLevel × BoundaryLink => p.2) h
        exact Quotient.sound ((collarFaceIdentification_eqvGen_iff x y).mpr ⟨ht, Quotient.exact hb⟩)
  · rintro ⟨t, q⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ (t, x), rfl⟩

/-- The actual radial quotient map is continuous. -/
theorem continuous_collarQuotientMap : Continuous collarQuotientMap :=
  isQuotientMap_collarPieceMap.continuous.quotient_lift _

/-- The actual native boundary-side quotient in radial coordinates is the product in its
quotient topology; this identifies coordinates, before transport from the original vertex cones. -/
def collarQuotientHomeomorph : CollarQuotient ≃ₜ VertexLevel × BoundaryLink where
  toEquiv := Equiv.ofBijective collarQuotientMap collarQuotientMap_bijective
  continuous_toFun := continuous_collarQuotientMap
  continuous_invFun := by
    let e := Equiv.ofBijective collarQuotientMap collarQuotientMap_bijective
    apply isQuotientMap_collarPieceMap.continuous_iff.mpr
    have hc : Continuous (fun x : CollarPieces => Quotient.mk
        (Relation.EqvGen.setoid CollarFaceIdentification) x) := continuous_quot_mk
    convert hc using 1
    funext x
    apply e.injective
    change e (e.symm _) = e (Quotient.mk _ x)
    rw [e.apply_symm_apply]
    rfl

end TauCeti.FigureEight
