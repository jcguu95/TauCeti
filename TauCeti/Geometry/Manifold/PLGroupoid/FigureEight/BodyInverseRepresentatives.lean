/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.InteriorWeightsAffine

/-!
# Original representatives of the actual native body inverse

Every actual inverse body-chart point has a positive original simplex with the
same tetrahedron tag and strict cutoff. Its original weights are exactly the
genuine affine model-weight recovery. The carrier remains the same prescribed
face quotient; no replacement parametrization is introduced.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- Every actual native body inverse has the same original positive strict-cutoff representative and
affine recovered weights. -/
theorem nativeBodyChart_inverse_representative (b : Bool) (p : CoreBody b) (q : NativeHalfSpace)
    (hq : q ∈ (nativeInteriorChart (.body b p)).target) :
    ∃ x : truncatedTetrahedron, x.val ∈ positiveTetrahedron ∧ x.val ∈ openCoreTetrahedron ∧
      Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x) =
        (nativeInteriorChart (.body b p)).symm q ∧ nativeSectorWeightsAffine 0 0 q.val =
          x.val.weights := by
  let e := nativeInteriorChart (.body b p)
  obtain ⟨x, hx⟩ := Quotient.mk_surjective (e.symm q)
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBody b := by
    rw [hx]
    have h := e.map_target hq
    simpa only [e, nativeInteriorChart_source, nativeInteriorSource] using h
  obtain ⟨hb, hp, ht⟩ := (coreBody_mk_iff b x).mp hs
  rcases x with ⟨b', x⟩
  change b' = b at hb
  subst b'
  have he : e (Quotient.mk (Relation.EqvGen.setoid FaceIdentification) (b, x)) = q := by
    rw [hx]
    exact e.right_inv hq
  refine ⟨x, hp, ht, hx, ?_⟩
  rw [← he]
  exact nativeBodyChart_recoveredWeights b p x hp ht

/-- The actual body source preserves its original tetrahedron tag on every actual representative. -/
theorem nativeBodyChart_source_original (b : Bool) (p : CoreBody b) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeInteriorChart (.body b
      p)).source) :
    x.1 = b ∧ x.2.val ∈ positiveTetrahedron ∧ x.2.val ∈ openCoreTetrahedron := by
  have hs : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ CoreBody b := by
    simpa only [nativeInteriorChart_source, nativeInteriorSource] using hx
  exact (coreBody_mk_iff b x).mp hs

/-- The genuine actual body chart uses its original common-model linear formula at every source
representative. -/
theorem nativeBodyChart_source_mk (b : Bool) (p : CoreBody b) (x : Pieces)
    (hx : Quotient.mk (Relation.EqvGen.setoid FaceIdentification) x ∈ (nativeInteriorChart (.body b
      p)).source) :
    (nativeInteriorChart (.body b p) (Quotient.mk _ x)).val = planeModelHomeomorph
      (edgeSectorCoordinates 0 0 x.2.val) := by
  obtain ⟨hb, hp, ht⟩ := nativeBodyChart_source_original b p x hx
  rcases x with ⟨b', x⟩
  change b' = b at hb
  subst b'
  exact nativeBodyChart_mk b p x hp ht

end TauCeti.FigureEight
