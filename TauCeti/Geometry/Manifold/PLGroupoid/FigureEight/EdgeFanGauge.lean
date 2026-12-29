/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeFanTopology

/-!
# The radial size of the actual six-sector fan

The polygonal plane gauge is exactly the sum of the two nonnegative native
transverse weights. The genuine fan homeomorphism therefore identifies strict
small transverse neighborhoods with open hexagonal plane disks.
-/

@[expose] public noncomputable section

open Topology

namespace TauCeti.FigureEight

/-- The primitive hexagonal gauge of the unfolded coordinate plane. -/
def edgeFanGauge (y : Fin 2 → ℝ) : ℝ := max (max |y 0| |y 1|) |y 0 + y 1|

/-- The native transverse weight sum is exactly the unfolded hexagonal gauge. -/
theorem edgeFanGauge_linear (n : Fin 6) (x : EdgeOrthant) :
    edgeFanGauge (edgeFanLinearMap n x.val) = x.val 0 + x.val 1 := by
  have hx0 := x.property 0
  have hx1 := x.property 1
  have hs := add_nonneg hx0 hx1
  have hn : -x.val 0 + -x.val 1 = -(x.val 0 + x.val 1) := by ring
  fin_cases n <;> norm_num [edgeFanGauge, edgeFanLinearMap, edgeFanRay] <;>
    simp only [hn, abs_neg, abs_of_nonneg hx0, abs_of_nonneg hx1, abs_of_nonneg hs,
      max_def] <;> split_ifs <;> linarith

/-- The unfolded polygonal radial gauge is continuous on the actual coordinate plane. -/
theorem continuous_edgeFanGauge : Continuous edgeFanGauge :=
  ((continuous_apply 0).abs.max (continuous_apply 1).abs).max
    (((continuous_apply 0).add (continuous_apply 1)).abs)

/-- The native transverse radius is unchanged on every actual cyclic fan ray path. -/
theorem edgeFanRadius_sound {x y : EdgeFanPieces}
    (h : Relation.EqvGen EdgeFanSeam x y) : x.2.val 0 + x.2.val 1 = y.2.val 0 + y.2.val 1 := by
  have hg := congrArg edgeFanGauge (edgeFanPieceMap_sound h)
  change edgeFanGauge (edgeFanLinearMap x.1 x.2.val) =
    edgeFanGauge (edgeFanLinearMap y.1 y.2.val) at hg
  simpa only [edgeFanGauge_linear] using hg

/-- The actual nonnegative transverse radius on the native cyclic-ray quotient. -/
def edgeFanRadius : EdgeFanQuotient → ℝ :=
  Quotient.lift (fun x : EdgeFanPieces => x.2.val 0 + x.2.val 1)
    (fun _ _ h => edgeFanRadius_sound h)

/-- The genuine native fan homeomorphism retains exactly the transverse barycentric radius. -/
theorem edgeFanQuotientHomeomorph_radius (q : EdgeFanQuotient) :
    edgeFanGauge (edgeFanQuotientHomeomorph q) = edgeFanRadius q := by
  induction q using Quotient.inductionOn with
  | h x => exact edgeFanGauge_linear x.1 x.2

/-- The native transverse radius is continuous in the actual fan quotient topology. -/
theorem continuous_edgeFanRadius : Continuous edgeFanRadius := by
  have h := continuous_edgeFanGauge.comp edgeFanQuotientHomeomorph.continuous
  simpa only [Function.comp_def, edgeFanQuotientHomeomorph_radius] using h

/-- A strict native transverse-size neighborhood of the actual cyclic fan quotient. -/
def edgeFanNeighborhood (δ : ℝ) : Set EdgeFanQuotient := {q | edgeFanRadius q < δ}

/-- The corresponding actual open hexagonal disk in the unfolded coordinate plane. -/
def edgeFanPlaneDisk (δ : ℝ) : Set (Fin 2 → ℝ) := {y | edgeFanGauge y < δ}

/-- Strict transverse-size neighborhoods are genuinely open in the native fan quotient. -/
theorem isOpen_edgeFanNeighborhood (δ : ℝ) : IsOpen (edgeFanNeighborhood δ) :=
  isOpen_lt continuous_edgeFanRadius continuous_const

/-- The unfolded strict hexagonal disk is open in the actual coordinate plane. -/
theorem isOpen_edgeFanPlaneDisk (δ : ℝ) : IsOpen (edgeFanPlaneDisk δ) :=
  isOpen_lt continuous_edgeFanGauge continuous_const

/-- Actual small fan neighborhoods are homeomorphic to the exact open hexagonal plane disks. -/
def edgeFanNeighborhoodHomeomorph (δ : ℝ) : edgeFanNeighborhood δ ≃ₜ edgeFanPlaneDisk δ :=
  edgeFanQuotientHomeomorph.subtype (fun q => by
    change edgeFanRadius q < δ ↔ edgeFanGauge (edgeFanQuotientHomeomorph q) < δ
    rw [edgeFanQuotientHomeomorph_radius])

end TauCeti.FigureEight
