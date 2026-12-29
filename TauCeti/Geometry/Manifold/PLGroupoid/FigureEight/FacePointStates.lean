/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreFaceChart

/-!
# Actual native inherited-face representatives

A point with exactly one missing original vertex is represented in the actual
two-state face system, retaining all original weights and the prescribed face.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The original face index of a missing vertex in either actual tetrahedron. -/
def faceNativeIndex (b : Bool) (g : Fin 4) : Fin 4 := if b then targetFace g else g

/-- The chosen actual native state has exactly the original missing vertex. -/
theorem faceNativeIndex_missing (b : Bool) (g : Fin 4) :
    (faceTwoState (faceNativeIndex b g) b).2 3 = g := by
  revert b g
  decide

/-- The inverse actual native face state retains the original point's vertex weights. -/
theorem faceTwoState_inverse_weights (f : Fin 4) (b : Bool)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (k : Fin 4) :
    ((faceTwoStateSimplexHomeomorph f b).symm x).weights k = x.weights ((faceTwoState f b).2 k) :=
      by
  have he := (faceTwoStateSimplexHomeomorph f b).apply_symm_apply x
  have hw := faceStatePoint_weights (faceTwoState f b) ((faceTwoStateSimplexHomeomorph f b).symm x)
    k
  change ((faceTwoStateSimplexHomeomorph f b) ((faceTwoStateSimplexHomeomorph f b).symm x)).weights
    ((faceTwoState f b).2 k) = _ at hw
  rw [he] at hw
  exact hw.symm

/-- Every actual native face interior point has its genuine two-state representative. -/
theorem facePoint_native_state (b : Bool) (g : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hg : x.weights g = 0) (hx : ∀ i, i ≠ g → 0 < x.weights i) :
    ∃ f : Fin 4, ∃ z : Convexity.StdSimplex ℝ (Fin 4),
      faceStatePoint (faceTwoState f b) z = (b, x) ∧ z.weights 3 = 0 ∧
      ∀ i : Fin 3, 0 < z.weights i.castSucc := by
  let f := faceNativeIndex b g
  let z := (faceTwoStateSimplexHomeomorph f b).symm x
  refine ⟨f, z, ?_, ?_, ?_⟩
  · exact Prod.ext rfl ((faceTwoStateSimplexHomeomorph f b).apply_symm_apply x)
  · rw [faceTwoState_inverse_weights, faceNativeIndex_missing]
    exact hg
  · intro i
    rw [faceTwoState_inverse_weights]
    have hi : i.castSucc ≠ (3 : Fin 4) := by
      have hil := i.isLt
      intro he
      have hv := congrArg Fin.val he
      change i.val = 3 at hv
      omega
    apply hx
    intro h
    apply hi
    apply (faceTwoState f b).2.injective
    exact h.trans (faceNativeIndex_missing b g).symm

end TauCeti.FigureEight
