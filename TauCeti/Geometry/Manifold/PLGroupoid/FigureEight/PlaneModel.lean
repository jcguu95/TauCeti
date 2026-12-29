/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.NativeCharts
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# One actual three-dimensional half-space model for the native charts

The original longitudinal coordinate and two native tangential coordinates
are reordered by a continuous linear equivalence. Translation by two in the
normal direction puts every bounded native interior source in the genuine
interior of the same product half-space used by the boundary charts.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Reorder the three native real coordinates into the existing boundary-normal model. -/
def planeModelLinearEquiv : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) where
  toFun q := ((q.2 0, q.2 1), q.1)
  invFun q := (q.2, ![q.1.1, q.1.2])
  left_inv q := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  right_inv q := rfl
  map_add' q r := rfl
  map_smul' c q := rfl
  continuous_toFun := (((continuous_apply 0).comp continuous_snd).prodMk
    ((continuous_apply 1).comp continuous_snd)).prodMk continuous_fst
  continuous_invFun := continuous_snd.prodMk (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)

/-- The actual affine translation placing bounded native charts above the model boundary. -/
def planeModelAffineMap : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  planeModelLinearEquiv.toContinuousLinearMap.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ _ ((0, 0), 2)

/-- The native affine model map has its original tangential coordinates and shifted height. -/
theorem planeModelAffineMap_apply (q : ℝ × (Fin 2 → ℝ)) :
    planeModelAffineMap q = ((q.2 0, q.2 1), q.1 + 2) := by
  change ((q.2 0, q.2 1), q.1) + ((0, 0), 2) = _
  simp

/-- The actual affine coordinate reordering and normal translation is a homeomorphism. -/
def planeModelHomeomorph : (ℝ × (Fin 2 → ℝ)) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun q := ((q.2 0, q.2 1), q.1 + 2)
  invFun q := (q.2 - 2, ![q.1.1, q.1.2])
  left_inv q := by
    apply Prod.ext
    · dsimp; ring
    · funext i; fin_cases i <;> rfl
  right_inv q := by
    apply Prod.ext
    · rfl
    · dsimp; ring
  continuous_toFun := (((continuous_apply 0).comp continuous_snd).prodMk
    ((continuous_apply 1).comp continuous_snd)).prodMk (continuous_fst.add continuous_const)
  continuous_invFun := (continuous_snd.sub continuous_const).prodMk (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)

/-- The actual model homeomorphism retains the genuine continuous affine formula. -/
theorem planeModelHomeomorph_apply (q : ℝ × (Fin 2 → ℝ)) :
    planeModelHomeomorph q = planeModelAffineMap q := (planeModelAffineMap_apply q).symm

/-- The genuine coordinate image of a native plane region in the same half-space model. -/
def planeModelRegion (U : Set (ℝ × (Fin 2 → ℝ))) : Set NativeHalfSpace :=
  {q | planeModelHomeomorph.symm q.val ∈ U}

/-- Actual native open plane regions give open coordinate images in the same half-space. -/
theorem isOpen_planeModelRegion (U : Set (ℝ × (Fin 2 → ℝ))) (hU : IsOpen U) : IsOpen
    (planeModelRegion U) :=
  hU.preimage (planeModelHomeomorph.symm.continuous.comp continuous_subtypeVal)

/-- Bounded native interior coordinates give a genuine half-space subspace homeomorphism. -/
def planeModelSubspaceHomeomorph (U : Set (ℝ × (Fin 2 → ℝ)))
    (hU : ∀ q ∈ U, 0 < q.1 + 2) : U ≃ₜ planeModelRegion U where
  toFun q := ⟨⟨planeModelHomeomorph q.val, (hU q.val q.property).le⟩, by
    change planeModelHomeomorph.symm (planeModelHomeomorph q.val) ∈ U
    rw [Homeomorph.symm_apply_apply]
    exact q.property⟩
  invFun q := ⟨planeModelHomeomorph.symm q.val.val, q.property⟩
  left_inv q := Subtype.ext (planeModelHomeomorph.symm_apply_apply q.val)
  right_inv q := Subtype.ext (Subtype.ext (planeModelHomeomorph.apply_symm_apply q.val.val))
  continuous_toFun := ((planeModelHomeomorph.continuous.comp continuous_subtypeVal).subtype_mk
    _).subtype_mk _
  continuous_invFun := (planeModelHomeomorph.symm.continuous.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _

/-- Genuine native interior coordinate images remain strictly above the model frontier. -/
theorem planeModelRegion_height_pos (U : Set (ℝ × (Fin 2 → ℝ))) (hU : ∀ q ∈ U, 0 < q.1 + 2)
    (q : planeModelRegion U) : 0 < q.val.val.2 := by
  have h := hU (planeModelHomeomorph.symm q.val.val) q.property
  have he := congrArg Prod.snd (planeModelHomeomorph.apply_symm_apply q.val.val)
  change (planeModelHomeomorph.symm q.val.val).1 + 2 = q.val.val.2 at he
  rw [he] at h
  exact h

/-- The actual ambient model has real dimension three. -/
theorem nativeModel_finrank : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp

end TauCeti.FigureEight
