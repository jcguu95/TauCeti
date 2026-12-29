/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FinitePolyhedralGluing

/-!
# Original affine maximum-weight polyhedra

Four closed affine maximum-weight cells cover all real model coordinates.
On an actual body-to-boundary transition, the maximum-weight vertex in each
cell is the genuine high vertex of the same original simplex representative.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The original affine weights whose vertex indexed by i is maximal. -/
def nativeWeightMaxCell (W : (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (i : Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∀ j, W q j ≤ W q i}

/-- Each original affine maximum-weight cell is an actual finite convex polyhedron. -/
theorem isConvexPolyhedron_nativeWeightMaxCell (W : (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (i : Fin 4) :
    TauCeti.IsConvexPolyhedron (nativeWeightMaxCell W i) := by
  let A : Fin 4 → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) := fun k =>
    (ContinuousLinearMap.proj k).toContinuousAffineMap.comp (W)
  have he : nativeWeightMaxCell W i = {q | ∀ j, (A j - A i) q ≤ 0} := by
    ext q
    simp [nativeWeightMaxCell, A]
  rw [he]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- The four genuine original affine maximum-weight cells cover every real model point. -/
theorem nativeWeightMaxCell_cover (W : (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] (Fin 4 → ℝ))) (q : (ℝ × ℝ) × ℝ) : q ∈ ⋃
    i, nativeWeightMaxCell W i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 4 => W q k) (by simp)
  exact mem_iUnion.mpr ⟨i, fun j => hi j (Finset.mem_univ j)⟩


end TauCeti.FigureEight
