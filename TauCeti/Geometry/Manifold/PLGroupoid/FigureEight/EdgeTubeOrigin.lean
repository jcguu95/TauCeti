/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeTubeSurjective
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeCrossOriginal

/-!
# Actual original identifications at the edge-fan origin

The six representatives of an actual edge point are connected by the prescribed
original face crossings. The proof retains the original ordered simplex and
uses actual quotient equalities through all six sectors.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- At the transverse origin every native sector exit is an actual zero face. -/
theorem edgeCycleState_origin_exit (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (h2 : z.weights 2 = 0) (h3 : z.weights 3 = 0) :
    edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 2 = 0 := by
  rw [edgeCycleState_orderedWeights]
  have ho : (1 : Equiv.Perm (Fin 4)).symm = 1 := inv_one
  by_cases hn : n.val % 2 = 0 <;>
    norm_num [edgeStateParity, hn, ho, Equiv.Perm.one_apply, Equiv.swap_apply_def, h2, h3]

/-- Consecutive actual origin representatives are equal in the unchanged original quotient. -/
theorem originalQuotient_edgeCycleState_origin_next (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (h2 : z.weights 2 = 0) (h3 : z.weights 3 = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (edgeCycleState
      c n) z) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint
        (edgeCycleState c (n + 1)) z) := by
  have h := originalQuotient_mk_edgeSectorCross c n (faceStatePoint (edgeCycleState c n) z).2
    (edgeCycleState_origin_exit c n z h2 h3)
  rw [← edgeCycleStateSimplex_next] at h
  exact h

/-- All six actual edge-origin states are joined to the first by original face crossings. -/
theorem originalQuotient_edgeCycleState_origin_zero (c : Fin 2) (n : Fin 6)
    (z : Convexity.StdSimplex ℝ (Fin 4)) (h2 : z.weights 2 = 0) (h3 : z.weights 3 = 0) :
    Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint (edgeCycleState
      c n) z) =
      Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (faceStatePoint
        (edgeCycleState c 0) z) := by
  have hs := fun k => originalQuotient_edgeCycleState_origin_next c k z h2 h3
  have h1 := (hs 0).symm
  have h2' := (hs 1).symm.trans h1
  have h3' := (hs 2).symm.trans h2'
  have h4 := (hs 3).symm.trans h3'
  have h5 := (hs 4).symm.trans h4
  fin_cases n
  · rfl
  · exact h1
  · exact h2'
  · exact h3'
  · exact h4
  · exact h5

/-- Equal native coordinates at the plane origin recover the same original ordered simplex. -/
theorem edgeCycleState_origin_simplex_eq (c : Fin 2) (n m : Fin 6)
    (z w : Convexity.StdSimplex ℝ (Fin 4))
    (h : edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2 =
      edgeSectorCoordinates c m (faceStatePoint (edgeCycleState c m) w).2)
    (hz2 : z.weights 2 = 0) (hz3 : z.weights 3 = 0) : z = w := by
  have hzplane : (edgeSectorCoordinates c n (faceStatePoint (edgeCycleState c n) z).2).2 = 0 := by
    have hzv : ![edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 2,
        edgeSectorOrderedWeights c n (faceStatePoint (edgeCycleState c n) z).2 3] = 0 := by
      ext k
      fin_cases k <;> rw [edgeCycleState_orderedWeights]
      all_goals by_cases hn : n.val % 2 = 0 <;>
        norm_num [edgeStateParity, hn, Equiv.swap_apply_def, hz2, hz3]
    change edgeFanLinearMap n _ = 0
    rw [hzv]
    ext k
    simp [edgeFanLinearMap]
  have hwv : ![edgeSectorOrderedWeights c m (faceStatePoint (edgeCycleState c m) w).2 2,
      edgeSectorOrderedWeights c m (faceStatePoint (edgeCycleState c m) w).2 3] = 0 := by
    have hh := congrArg (fun q => edgeFanLinearInverse m q.2) h
    change edgeFanLinearInverse m _ = edgeFanLinearInverse m (edgeFanLinearMap m _) at hh
    rw [hzplane, edgeFanLinear_left_inv] at hh
    simpa [edgeFanLinearInverse] using hh.symm
  have hw2 := congrFun hwv 0
  have hw3 := congrFun hwv 1
  rw [edgeCycleState_orderedWeights] at hw2 hw3
  have hwzero : w.weights 2 = 0 ∧ w.weights 3 = 0 := by
    by_cases hm : m.val % 2 = 0 <;>
      norm_num [edgeStateParity, hm, Equiv.swap_apply_def] at hw2 hw3 ⊢ <;>
      constructor <;> linarith

  have hz := edgeCycleStateCoordinates_endpoints c n z
  have hw := edgeCycleStateCoordinates_endpoints c m w
  rw [h] at hz
  apply Convexity.StdSimplex.ext
  ext k
  fin_cases k
  · exact hz.1.symm.trans hw.1
  · exact hz.2.symm.trans hw.2
  · exact hz2.trans hwzero.1.symm
  · exact hz3.trans hwzero.2.symm

end TauCeti.FigureEight
