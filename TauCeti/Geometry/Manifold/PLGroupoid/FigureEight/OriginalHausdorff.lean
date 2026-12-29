/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceStateClosed
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Hausdorff topology of the actual original face quotient

The native original carrier is compact and Hausdorff, and its actual face
relation is closed. Its quotient map is closed and proper; the product quotient
map then proves the actual quotient diagonal is closed.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual original native face-quotient map is closed. -/
theorem isClosedMap_originalQuotient_mk : IsClosedMap
    (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) := by
  intro K hK
  have hq : IsQuotientMap (@Quotient.mk' OriginalPieces
      (Relation.EqvGen.setoid OriginalFaceIdentification)) := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isClosed_preimage]
  have he : (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹'
      ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) '' K) =
      Prod.snd '' {p : OriginalPieces × OriginalPieces | p.1 ∈ K ∧
        Relation.EqvGen OriginalFaceIdentification p.1 p.2} := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(y, x), ⟨hy, Quotient.exact h⟩, rfl⟩
    · rintro ⟨⟨y, x⟩, ⟨hy, h⟩, rfl⟩
      exact ⟨y, hy, Quotient.sound h⟩
  rw [he]
  have hs : IsClosed {p : OriginalPieces × OriginalPieces | p.1 ∈ K ∧
      Relation.EqvGen OriginalFaceIdentification p.1 p.2} :=
    (hK.preimage continuous_fst).inter isClosed_originalEqvGen
  exact (hs.isCompact.image continuous_snd).isClosed

/-- Every actual original face-equivalence fiber is compact in the same native carrier. -/
theorem isCompact_originalQuotient_fiber (q : OriginalQuotient) : IsCompact
    ((@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) ⁻¹' {q}) :=
      by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hs : IsClosed {y : OriginalPieces | Relation.EqvGen OriginalFaceIdentification x y} :=
    isClosed_originalEqvGen.preimage (continuous_const.prodMk continuous_id)
  convert hs.isCompact using 1
  ext y
  change Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) y =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) x ↔
    Relation.EqvGen OriginalFaceIdentification x y
  constructor
  · intro h
    exact Quotient.exact h.symm
  · intro h
    exact (Quotient.sound h).symm

/-- The actual original native face-quotient map is proper, with no Hausdorff quotient assumption.
-/
theorem isProperMap_originalQuotient_mk : IsProperMap
    (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification)) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_quot_mk, isClosedMap_originalQuotient_mk, isCompact_originalQuotient_fiber⟩

/-- The product of the same actual original native quotient map is a quotient map. -/
theorem isQuotientMap_originalQuotient_prod : IsQuotientMap (Prod.map
    (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification))
    (@Quotient.mk' OriginalPieces (Relation.EqvGen.setoid OriginalFaceIdentification))) := by
  have hp := isProperMap_originalQuotient_mk.prodMap isProperMap_originalQuotient_mk
  apply hp.isClosedMap.isQuotientMap hp.continuous
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
  exact ⟨(a, b), rfl⟩

/-- The actual original prescribed-face quotient is Hausdorff in its native quotient topology. -/
instance : T2Space OriginalQuotient := by
  apply t2_iff_isClosed_diagonal.mpr
  rw [← isQuotientMap_originalQuotient_prod.isCoinducing.isClosed_preimage]
  convert isClosed_originalEqvGen using 1
  ext p
  change Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) p.1 =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) p.2 ↔
    Relation.EqvGen OriginalFaceIdentification p.1 p.2
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

end TauCeti.FigureEight
