/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusLocalCharts

/-!
# Actual local lifts of the native boundary torus

The genuine rectangular chart coordinates project back to the same torus.
Compared with any original developed coordinates, their shifts have exactly
the original horizontal unit and vertical four-unit periods.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual local torus chart coordinates project back to the same native quotient point. -/
theorem torusLocalChart_lift (a b : ℝ) (q : BoundaryTorus) (hq : q ∈ (torusLocalChart a b).source) :
    (((torusLocalChart a b q).1 : ℝ) : AddCircle (1 : ℝ)) = q.1 ∧
      (((torusLocalChart a b q).2 : ℝ) : AddCircle (4 : ℝ)) = q.2 := by
  have h := (torusLocalChart a b).left_inv hq
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The genuine native link chart coordinates project to the original eight-triangle torus map. -/
theorem boundaryLinkLocalHomeomorph_lift (a b : ℝ) (q : BoundaryLinkChartSource a b) :
    ((((boundaryLinkLocalHomeomorph a b q).val.1 : ℝ) : AddCircle (1 : ℝ)),
      (((boundaryLinkLocalHomeomorph a b q).val.2 : ℝ) : AddCircle (4 : ℝ))) =
        boundaryLinkTorusHomeomorph q.val := by
  apply Prod.ext
  · exact (torusLocalChart_lift a b (boundaryLinkTorusHomeomorph q.val) q.property).1
  · exact (torusLocalChart_lift a b (boundaryLinkTorusHomeomorph q.val) q.property).2

/-- Every actual local lift differs from the original developed coordinates by the exact native
periods. -/
theorem torusLocalChart_period_shift (a b : ℝ) (x : ℝ × ℝ)
    (hx : ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ))) ∈ (torusLocalChart a b).source) :
    ∃ n m : ℤ,
      (torusLocalChart a b ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ)))).1 = x.1 + n ∧
      (torusLocalChart a b ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ)))).2 = x.2 + 4 * m
        := by
  obtain ⟨h0, h1⟩ := torusLocalChart_lift a b _ hx
  have hn : (((torusLocalChart a b ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ)))).1 - x.1 :
    ℝ) :
      AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub, h0]; simp
  have hm : (((torusLocalChart a b ((x.1 : AddCircle (1 : ℝ)), (x.2 : AddCircle (4 : ℝ)))).2 - x.2 :
    ℝ) :
      AddCircle (4 : ℝ)) = 0 := by rw [AddCircle.coe_sub, h1]; simp
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hn
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (4 : ℝ)).mp hm
  simp only [zsmul_eq_mul, mul_one] at hn hm
  exact ⟨n, m, by linarith, by linarith⟩

end TauCeti.FigureEight
