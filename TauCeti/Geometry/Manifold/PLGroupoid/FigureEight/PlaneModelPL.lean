/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PlaneModel
public import TauCeti.Topology.PL.Map

/-!
# Actual affine compatibility of the common native model

The coordinate reordering and height translation, and its inverse, are genuine
continuous affine maps of the original three real coordinates. Their PL
properties hold on every real coordinate subset.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The genuine continuous affine inverse of the native model reordering and translation. -/
def planeModelInverseAffine : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (ℝ × (Fin 2 → ℝ)) :=
  planeModelLinearEquiv.symm.toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ (-2, ![0, 0])

/-- The actual inverse model formula recovers the original height and two tangential coordinates. -/
theorem planeModelInverseAffine_apply (q : (ℝ × ℝ) × ℝ) :
    planeModelInverseAffine q = (q.2 - 2, ![q.1.1, q.1.2]) := by
  change (q.2, ![q.1.1, q.1.2]) + (-2, ![0, 0]) = _
  apply Prod.ext
  · simp [sub_eq_add_neg]
  · funext i; fin_cases i <;> simp

/-- The genuine native model inverse is exactly the original continuous affine recovery. -/
theorem planeModelHomeomorph_symm_apply (q : (ℝ × ℝ) × ℝ) :
    planeModelHomeomorph.symm q = planeModelInverseAffine q :=
  (planeModelInverseAffine_apply q).symm

/-- The actual native common-model homeomorphism is PL on every original coordinate subset. -/
theorem isPLOn_planeModelHomeomorph (s : Set (ℝ × (Fin 2 → ℝ))) :
    TauCeti.IsPLOn planeModelHomeomorph s :=
  (TauCeti.isPLOn_continuousAffineMap planeModelAffineMap s).congr (fun q _ =>
    planeModelHomeomorph_apply q)

/-- The actual inverse native common-model homeomorphism is PL on every real model-coordinate
subset. -/
theorem isPLOn_planeModelHomeomorph_symm (s : Set ((ℝ × ℝ) × ℝ)) :
    TauCeti.IsPLOn planeModelHomeomorph.symm s :=
  (TauCeti.isPLOn_continuousAffineMap planeModelInverseAffine s).congr (fun q _ =>
    planeModelHomeomorph_symm_apply q)

end TauCeti.FigureEight
