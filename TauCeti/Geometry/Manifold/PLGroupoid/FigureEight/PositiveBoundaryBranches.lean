/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositiveEdgeCharts

/-!
# Positive actual local boundary-sector transitions

Near each true original boundary-sector point the genuine torus lift has one
fixed integer period translation. Composing that exact original affine branch
with the adjusted original inverse weights gives a positive affine transition.
The original periods and actual original source are retained, including seams.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- Every genuine original boundary period branch followed by adjusted inverse weights is the
certified affine transition. -/
theorem boundarySectorAffine_comp_oriented_inverse (j : NativeChartIndex) (k : NativeOriginalBranch
    j)
    (b : Bool) (i : Fin 4) (n m : ℤ) :
    (boundarySectorAffine b i n m).comp (nativeOrientedWeights j k) =
      (originalBoundaryAffine b i n m).comp (nativeOrientationInverse
        (nativeOriginalOrientationBranch j k)) := by
  apply ContinuousAffineMap.ext
  intro q
  change boundarySectorAffine b i n m (nativeOrientedWeights j k q) = _
  rw [← originalWeightsAffine_nativeOrientationInverse j k q]
  rfl

/-- The true boundary-sector formula composed with genuine adjusted inverse weights is positive PL
on its actual source. -/
theorem isPositivePLOn_boundarySector_comp_orientedWeights (j : NativeChartIndex) (k :
    NativeOriginalBranch j)
    (b : Bool) (i : Fin 4) (a d : ℝ) (s : Set ((ℝ × ℝ) × ℝ))
    (hs : ∀ q ∈ s, nativeOrientedWeights j k q ∈ boundarySectorSource b i a d) :
    IsPositivePLOn (boundarySectorCoordinates b i a d ∘ nativeOrientedWeights j k) s := by
  intro q hq
  let W := nativeOrientedWeights j k
  obtain ⟨n, m, V, hV, he⟩ := boundarySectorCoordinates_local_affine b i a d (W q) (hs q hq)
  let A := (boundarySectorAffine b i n m).comp W
  have hpos : 0 < nativeAffineDet A := by
    change 0 < nativeAffineDet ((boundarySectorAffine b i n m).comp (nativeOrientedWeights j k))
    rw [boundarySectorAffine_comp_oriented_inverse]
    exact nativeOrientationTransition_det_pos (nativeOriginalOrientationBranch j k) (.boundary b i n
      m)
  have hU : W ⁻¹' V ∈ 𝓝[s] q :=
    mem_nhdsWithin_of_mem_nhds (W.continuous.continuousAt.preimage_mem_nhds hV)
  refine ⟨W ⁻¹' V, hU, (isPositivePiecewiseAffineOn_affine A (W ⁻¹' V) hpos).congr ?_⟩
  intro y hy
  exact he hy

end TauCeti.FigureEight
