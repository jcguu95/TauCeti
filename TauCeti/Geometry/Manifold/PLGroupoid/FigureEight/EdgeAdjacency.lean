/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeStates

/-!
# Actual adjacency of prescribed native edge states

Allowed endpoint-preserving original face transitions go to the next or previous
native sector, with the actual missing-face vertex recorded in either direction.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- Every allowed forward native state crossing is one of the two actual adjacent sector crossings. -/
theorem edgeCycleState_forward_adjacent (c : Fin 2) (n : Fin 6) (f : Fin 4)
    (hb : (edgeCycleState c n).1 = false)
    (hf : f = (edgeCycleState c n).2 2 ∨ f = (edgeCycleState c n).2 3) :
    ∃ m : Fin 6, (edgeCycleState c m).1 = true ∧
      (∀ i, (edgeCycleState c m).2 i = facePerm f ((edgeCycleState c n).2 i)) ∧
      ((m = n + 1 ∧ f = edgeSectorOrder c n 2) ∨ (n = m + 1 ∧ f = edgeSectorOrder c n 3)) := by
  revert c n f
  decide

/-- Every allowed backward native state crossing is one of the two actual adjacent sector crossings. -/
theorem edgeCycleState_backward_adjacent (c : Fin 2) (n : Fin 6) (f : Fin 4)
    (hb : (edgeCycleState c n).1 = true)
    (hf : targetFace f = (edgeCycleState c n).2 2 ∨ targetFace f = (edgeCycleState c n).2 3) :
    ∃ m : Fin 6, (edgeCycleState c m).1 = false ∧
      (∀ i, (edgeCycleState c m).2 i = (facePerm f).symm ((edgeCycleState c n).2 i)) ∧
      ((m = n + 1 ∧ targetFace f = edgeSectorOrder c n 2) ∨
        (n = m + 1 ∧ targetFace f = edgeSectorOrder c n 3)) := by
  revert c n f
  decide

/-- The next actual sector's entry face is the prescribed paired exit face. -/
theorem edgeSectorOrder_next_entry (c : Fin 2) (n : Fin 6) :
    edgeSectorOrder c (n + 1) 3 = targetFace (edgeSectorOrder c n 2) := by
  revert c n
  decide

/-- The actual forward exit permutation uses the original missing-face index. -/
theorem edgeSectorCrossPermutation_false (c : Fin 2) (n : Fin 6)
    (hb : (edgeCycleSector c n).1 = false) :
    edgeSectorCrossPermutation c n = facePerm (edgeSectorOrder c n 2) := by
  simp [edgeSectorCrossPermutation, edgeSectorOrder, hb]

/-- The actual backward exit permutation uses the inverse original paired-face map. -/
theorem edgeSectorCrossPermutation_true (c : Fin 2) (n : Fin 6)
    (hb : (edgeCycleSector c n).1 = true) :
    edgeSectorCrossPermutation c n = (facePerm (targetFace (edgeSectorOrder c n 2))).symm := by
  simp [edgeSectorCrossPermutation, edgeSectorOrder, hb]

end TauCeti.FigureEight
