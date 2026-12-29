/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FaceTubeKernel

/-!
# Exact open coordinate region of the native inherited-face tubes

The signed normal coordinate recovers the missing native weight through its
absolute value. The two tangential coordinates and the native total-one
identity recover the three original face weights, with their actual strict
compact-core bounds.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The native recovered face-tube weights sum to one throughout coordinate space. -/
theorem faceTubeRecoveredWeights_total (q : ℝ × (Fin 2 → ℝ)) :
    ∑ k, faceTubeRecoveredWeights q k = 1 := by
  simp only [Fin.sum_univ_four, faceTubeRecoveredWeights]
  norm_num

/-- All four recovered original face-tube weights vary continuously with the signed coordinates. -/
theorem continuous_faceTubeRecoveredWeights : Continuous faceTubeRecoveredWeights := by
  have h0 : Continuous (fun q : ℝ × (Fin 2 → ℝ) => q.2 0) := (continuous_apply 0).comp
    continuous_snd
  have h1 : Continuous (fun q : ℝ × (Fin 2 → ℝ) => q.2 1) := (continuous_apply 1).comp
    continuous_snd
  have hn : Continuous (fun q : ℝ × (Fin 2 → ℝ) => |q.1|) := continuous_fst.abs
  apply continuous_pi
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact ((continuous_const.sub hn).sub h0).sub h1
  · exact hn

/-- The actual open coordinate image of the native signed inherited-face tube. -/
def faceTubePlaneRegion (δ : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {q | (∀ i : Fin 3, δ < faceTubeRecoveredWeights q i.castSucc ∧ faceTubeRecoveredWeights q
    i.castSucc < 3 / 4) ∧
    |q.1| < δ}

/-- The actual signed inherited-face tube coordinate image is open in three-dimensional coordinate
space. -/
theorem isOpen_faceTubePlaneRegion (δ : ℝ) : IsOpen (faceTubePlaneRegion δ) := by
  have he : faceTubePlaneRegion δ = (⋂ i : Fin 3,
      {q : ℝ × (Fin 2 → ℝ) | δ < faceTubeRecoveredWeights q i.castSucc ∧ faceTubeRecoveredWeights q
        i.castSucc < 3 / 4}) ∩
        {q | |q.1| < δ} := by
    ext q; simp [faceTubePlaneRegion]
  rw [he]
  exact (isOpen_iInter_of_finite fun i : Fin 3 =>
    (isOpen_lt continuous_const ((continuous_apply i.castSucc).comp
      continuous_faceTubeRecoveredWeights)).inter
      (isOpen_lt ((continuous_apply i.castSucc).comp continuous_faceTubeRecoveredWeights)
        continuous_const)).inter
        (isOpen_lt continuous_fst.abs continuous_const)

/-- Every native actual tube piece has its signed coordinates in the exact open plane region. -/
theorem faceTubeCoordinates_mem (δ : ℝ) (x : FaceTubePieces δ) :
    faceTubeCoordinates δ x ∈ faceTubePlaneRegion δ := by
  constructor
  · intro i
    rw [faceTubeCoordinates_recover]
    exact x.2.property.1 i
  · rw [faceTubeCoordinates_radius]
    exact x.2.property.2

/-- Every actual original-kernel face-tube quotient coordinate lies in its true open plane region.
-/
theorem faceTubeQuotientCoordinates_mem (f : Fin 4) (δ : ℝ) (q : FaceTubeQuotient f δ) :
    faceTubeQuotientCoordinates f δ q ∈ faceTubePlaneRegion δ := by
  induction q using Quotient.inductionOn with
  | h x => exact faceTubeCoordinates_mem δ x

/-- The actual standard-simplex point reconstructed from a native face-tube plane-region point. -/
def faceTubePlaneSimplex (δ : ℝ) (q : faceTubePlaneRegion δ) :
    Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (faceTubeRecoveredWeights q.val)
  nonneg k := by
    have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg q.val.1) q.property.2
    change 0 ≤ faceTubeRecoveredWeights q.val k
    fin_cases k
    · exact (hδ.trans (q.property.1 0).1).le
    · exact (hδ.trans (q.property.1 1).1).le
    · exact (hδ.trans (q.property.1 2).1).le
    · exact abs_nonneg q.val.1
  total := by simpa [Finsupp.sum_fintype] using faceTubeRecoveredWeights_total q.val

/-- The reconstructed native point retains precisely the actual recovered original vertex weights.
-/
@[simp] theorem faceTubePlaneSimplex_weights (δ : ℝ) (q : faceTubePlaneRegion δ) (k : Fin 4) :
    (faceTubePlaneSimplex δ q).weights k = faceTubeRecoveredWeights q.val k := by
  simp [faceTubePlaneSimplex]

/-- The actual inverse simplex lies in the true native face tube. -/
theorem faceTubePlaneSimplex_mem (δ : ℝ) (q : faceTubePlaneRegion δ) :
    faceTubePlaneSimplex δ q ∈ faceBaseTube δ := by
  constructor
  · intro i
    rw [faceTubePlaneSimplex_weights]
    exact q.property.1 i
  · rw [faceTubePlaneSimplex_weights]
    exact q.property.2

/-- The actual native reconstructed simplex depends continuously on the true plane-region topology.
-/
theorem continuous_faceTubePlaneSimplex (δ : ℝ) : Continuous (faceTubePlaneSimplex δ) := by
  apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi
  intro k
  have h : Continuous (fun q : faceTubePlaneRegion δ => faceTubeRecoveredWeights q.val k) :=
    ((continuous_apply k).comp continuous_faceTubeRecoveredWeights).comp continuous_subtypeVal
  simpa only [Function.comp_def, faceTubePlaneSimplex_weights] using h

end TauCeti.FigureEight
