/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TriangleNormalize
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Genuine local plane charts of the same native boundary torus

The two actual additive-circle quotient parametrizations give open rectangular
charts on the original native torus. Pullback through the proved actual
boundary-link homeomorphism retains the eight original truncation triangles.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

local instance : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

/-- The two actual quotient parametrizations, inverted to chart the same native torus. -/
def torusLocalChart (a b : ℝ) : OpenPartialHomeomorph BoundaryTorus (ℝ × ℝ) :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).prod
    (AddCircle.openPartialHomeomorphCoe (4 : ℝ) b)).symm

/-- The actual native torus chart excludes precisely the two chosen quotient cuts. -/
theorem torusLocalChart_source (a b : ℝ) :
    (torusLocalChart a b).source = {q | q.1 ≠ (a : AddCircle (1 : ℝ)) ∧ q.2 ≠ (b : AddCircle (4 :
      ℝ))} := by
  ext q
  simp [torusLocalChart]

/-- The actual native chart image is its original open rectangle. -/
theorem torusLocalChart_target (a b : ℝ) :
    (torusLocalChart a b).target = Ioo a (a + 1) ×ˢ Ioo b (b + 4) := by
  ext q
  simp [torusLocalChart]

/-- The native boundary-link chart source is the actual torus-chart pullback. -/
def BoundaryLinkChartSource (a b : ℝ) : Set BoundaryLink :=
  boundaryLinkTorusHomeomorph ⁻¹' (torusLocalChart a b).source

/-- The actual boundary-link chart sources are open in the same native quotient. -/
theorem isOpen_boundaryLinkChartSource (a b : ℝ) : IsOpen (BoundaryLinkChartSource a b) :=
  (torusLocalChart a b).open_source.preimage boundaryLinkTorusHomeomorph.continuous

/-- The original eight-triangle link source has the same actual local plane chart. -/
def boundaryLinkLocalHomeomorph (a b : ℝ) :
    BoundaryLinkChartSource a b ≃ₜ (torusLocalChart a b).target :=
  (boundaryLinkTorusHomeomorph.subtype (fun _ => Iff.rfl)).trans
    (torusLocalChart a b).toHomeomorphSourceTarget

end TauCeti.FigureEight
