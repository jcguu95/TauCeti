/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeFanGauge
public import TauCeti.Topology.PL.Product

/-!
# PL structure of the actual native hexagonal gauge

The native transverse gauge is the maximum of three absolute linear forms.
The two closed affine half-spaces of a real pair give an actual finite
polyhedral cover for its maximum. Composition proves the original gauge PL
on every real coordinate subset.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- The actual maximum of two real coordinates has a finite affine half-space decomposition. -/
theorem isPiecewiseAffineOn_realPairMax (s : Set (ℝ × ℝ)) :
    TauCeti.IsPiecewiseAffineOn (fun q : ℝ × ℝ => max q.1 q.2) s := by
  let A : Bool → ((ℝ × ℝ) →ᴬ[ℝ] ℝ) := fun b => if b then
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap else
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let C : Bool → Set (ℝ × ℝ) := fun b => if b then {q | q.1 ≤ q.2} else {q | q.2 ≤ q.1}
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := A) ?_ ?_ ?_
  · intro b
    cases b
    · exact TauCeti.isConvexPolyhedron_setOf_apply_le_apply
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
        (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    · exact TauCeti.isConvexPolyhedron_setOf_apply_le_apply
        (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  · intro q _
    rcases le_total q.1 q.2 with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  · intro b q hq
    cases b
    · exact max_eq_left hq.2
    · exact max_eq_right hq.2

/-- The actual maximum of two real coordinates is PL on every subset. -/
theorem isPLOn_realPairMax (s : Set (ℝ × ℝ)) :
    TauCeti.IsPLOn (fun q : ℝ × ℝ => max q.1 q.2) s :=
  (isPiecewiseAffineOn_realPairMax s).isPLOn

/-- The actual native hexagonal transverse gauge is PL on every real coordinate subset. -/
theorem isPLOn_edgeFanGauge (s : Set (Fin 2 → ℝ)) : TauCeti.IsPLOn edgeFanGauge s := by
  let p : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun k => ContinuousLinearMap.proj k
  have h0 : TauCeti.IsPLOn (fun q : Fin 2 → ℝ => |q 0|) s :=
    (TauCeti.isPLOn_abs univ).comp
      (TauCeti.isPLOn_continuousAffineMap (p 0).toContinuousAffineMap s) (mapsTo_univ _ _)
  have h1 : TauCeti.IsPLOn (fun q : Fin 2 → ℝ => |q 1|) s :=
    (TauCeti.isPLOn_abs univ).comp
      (TauCeti.isPLOn_continuousAffineMap (p 1).toContinuousAffineMap s) (mapsTo_univ _ _)
  have hs : TauCeti.IsPLOn (fun q : Fin 2 → ℝ => |q 0 + q 1|) s :=
    (TauCeti.isPLOn_abs univ).comp
      (TauCeti.isPLOn_continuousAffineMap (p 0 + p 1).toContinuousAffineMap s) (mapsTo_univ _ _)
  have hm : TauCeti.IsPLOn (fun q : Fin 2 → ℝ => max |q 0| |q 1|) s :=
    (isPLOn_realPairMax univ).comp (h0.prodMk h1) (mapsTo_univ _ _)
  exact (isPLOn_realPairMax univ).comp (hm.prodMk hs) (mapsTo_univ _ _)

end TauCeti.FigureEight
