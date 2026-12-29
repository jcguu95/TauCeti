/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.TorusLiftAffine
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeAffine

/-!
# Affine native boundary-sector formulas in original vertex weights

The original affine development divided by its transverse mass gives the
normalized link coordinates. On a neighborhood with one actual torus period
shift, multiplying the genuine lift by the same transverse mass cancels that
division. The resulting native tangential coordinates and inward height are
continuous affine in the original vertex weights. Identification of these
sector formulas with every actual quotient chart remains a separate step.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- Each original native developed boundary coordinate is continuous linear in vertex weights. -/
def boundaryDevelopmentCLM (b : Bool) (i : Fin 4) (a : Fin 2) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin 4, (4 * (boundaryVertex b i j a : ℝ)) • ContinuousLinearMap.proj j

/-- The actual continuous linear boundary development has precisely its original weight formula. -/
theorem boundaryDevelopmentCLM_apply (b : Bool) (i : Fin 4) (a : Fin 2) (w : Fin 4 → ℝ) :
    boundaryDevelopmentCLM b i a w = boundaryDevelopment b i w a := by
  simp [boundaryDevelopmentCLM, boundaryDevelopment, Fin.sum_univ_four]
  ring

/-- The original normalized two-dimensional link development from native cone weights. -/
def boundaryNormalizedPlane (b : Bool) (i : Fin 4) (w : Fin 4 → ℝ) : ℝ × ℝ :=
  (boundaryDevelopmentCLM b i 0 w / (4 * (1 - w i)),
    boundaryDevelopmentCLM b i 1 w / (4 * (1 - w i)))

/-- The true original-weight source of a native normalized local boundary rectangle. -/
def boundarySectorSource (b : Bool) (i : Fin 4) (a d : ℝ) : Set (Fin 4 → ℝ) :=
  {w | w i < 1 ∧ nativeTorusProjection (boundaryNormalizedPlane b i w) ∈ (torusLocalChart a
    d).source}

/-- Original transverse scaling of the actual local torus lift, with the original inward height. -/
def boundarySectorCoordinates (b : Bool) (i : Fin 4) (a d : ℝ) (w : Fin 4 → ℝ) : (ℝ × ℝ) × ℝ :=
  let t := torusLocalChart a d (nativeTorusProjection (boundaryNormalizedPlane b i w))
  ((4 * (1 - w i) * t.1, 4 * (1 - w i) * t.2), 3 / 4 - w i)

/-- A fixed original torus-period branch of the genuine native boundary-sector chart. -/
def boundarySectorAffine (b : Bool) (i : Fin 4) (n m : ℤ) : (Fin 4 → ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (((boundaryDevelopmentCLM b i 0 - (4 * (n : ℝ)) • p).prod
    (boundaryDevelopmentCLM b i 1 - (16 * (m : ℝ)) • p)).prod (-p)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ ((4 * (n : ℝ), 16 * (m : ℝ)), 3 / 4)

/-- Each fixed native period branch retains the actual affine original-weight formula. -/
theorem boundarySectorAffine_apply (b : Bool) (i : Fin 4) (n m : ℤ) (w : Fin 4 → ℝ) :
    boundarySectorAffine b i n m w =
      ((boundaryDevelopmentCLM b i 0 w + 4 * (1 - w i) * n,
        boundaryDevelopmentCLM b i 1 w + 16 * (1 - w i) * m), 3 / 4 - w i) := by
  apply Prod.ext
  · apply Prod.ext <;> simp [boundarySectorAffine] <;> ring
  · simp [boundarySectorAffine]; ring

/-- The normalized original link development is continuous at every true cone-source weight. -/
theorem continuousAt_boundaryNormalizedPlane (b : Bool) (i : Fin 4) (w : Fin 4 → ℝ) (hw : w i ≠ 1) :
    ContinuousAt (boundaryNormalizedPlane b i) w := by
  have hn : 4 * (1 - w i) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw.symm)
  have hd : Continuous (fun q : Fin 4 → ℝ => 4 * (1 - q i)) :=
    (continuous_const.sub (continuous_apply i)).const_mul 4
  exact (((boundaryDevelopmentCLM b i 0).continuous.continuousAt).div hd.continuousAt hn).prodMk
    (((boundaryDevelopmentCLM b i 1).continuous.continuousAt).div hd.continuousAt hn)

/-- Actual normalized lift agreement cancels to a native affine branch in the original weights. -/
theorem boundarySectorCoordinates_eq_affine (b : Bool) (i : Fin 4) (a d : ℝ) (n m : ℤ)
    (w : Fin 4 → ℝ) (hw : w i ≠ 1)
    (he : torusLocalChart a d (nativeTorusProjection (boundaryNormalizedPlane b i w)) =
      torusPeriodAffine n m (boundaryNormalizedPlane b i w)) :
    boundarySectorCoordinates b i a d w = boundarySectorAffine b i n m w := by
  have hn : 4 * (1 - w i) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw.symm)
  rw [boundarySectorCoordinates, he, torusPeriodAffine_apply, boundarySectorAffine_apply]
  apply Prod.ext
  · apply Prod.ext
    · dsimp [boundaryNormalizedPlane]
      field_simp [hn]
    · dsimp [boundaryNormalizedPlane]
      field_simp [hn]
      ring
  · rfl

/-- Every actual native boundary-sector point has one genuine affine original-weight formula near
it. -/
theorem boundarySectorCoordinates_local_affine (b : Bool) (i : Fin 4) (a d : ℝ)
    (w : Fin 4 → ℝ) (hw : w ∈ boundarySectorSource b i a d) :
    ∃ n m : ℤ, ∃ V : Set (Fin 4 → ℝ), V ∈ 𝓝 w ∧
      EqOn (boundarySectorCoordinates b i a d) (boundarySectorAffine b i n m) V := by
  obtain ⟨n, m, U, hU, hwU, he⟩ := torusLocalChart_local_affine a d (boundaryNormalizedPlane b i w)
    hw.2
  let V := {q : Fin 4 → ℝ | q i < 1} ∩ boundaryNormalizedPlane b i ⁻¹' U
  have hV : V ∈ 𝓝 w := inter_mem
    ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hw.1)
    ((continuousAt_boundaryNormalizedPlane b i w hw.1.ne).preimage_mem_nhds (hU.mem_nhds hwU))
  refine ⟨n, m, V, hV, ?_⟩
  intro q hq
  exact boundarySectorCoordinates_eq_affine b i a d n m q hq.1.ne (he hq.2)

/-- The genuine scaled native boundary-sector formula is PL on its original-weight source. -/
theorem isPLOn_boundarySectorCoordinates (b : Bool) (i : Fin 4) (a d : ℝ) :
    TauCeti.IsPLOn (boundarySectorCoordinates b i a d) (boundarySectorSource b i a d) := by
  rw [TauCeti.isPLOn_iff]
  intro w hw
  obtain ⟨n, m, V, hV, he⟩ := boundarySectorCoordinates_local_affine b i a d w hw
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV,
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap (boundarySectorAffine b i n m) V).congr he⟩

end TauCeti.FigureEight
