/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.PositivePL

/-!
# Positive affine gluing across original finite polyhedral seams

Intersect each original closed inverse cell with its local affine pieces.
Every determinant certificate belongs to the unchanged actual affine map.
Cells missing a point are excluded on a neighborhood, without creating an
orientation-reversing artificial affine piece on an empty trace.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- A finite-index positive affine decomposition in precisely the original model. -/
theorem isPositivePiecewiseAffineOn_of_finite {ι : Type*} [Finite ι]
    {f : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ)} {s : Set ((ℝ × ℝ) × ℝ)}
    (C : ι → Set ((ℝ × ℝ) × ℝ))
    (A : ι → (((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)))
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i)) (hs : s ⊆ ⋃ i, C i)
    (he : ∀ i, EqOn f (A i) (s ∩ C i)) (hpos : ∀ i, 0 < nativeAffineDet (A i)) :
    IsPositivePiecewiseAffineOn f s := by
  classical
  let _ := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, C ∘ e.symm, A ∘ e.symm, fun i => hC (e.symm i), ?_,
    fun i => he (e.symm i), fun i => hpos (e.symm i)⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
  refine mem_iUnion.mpr ⟨e i, ?_⟩
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi

/-- A genuine positive affine map is positive PL on every original source. -/
theorem isPositivePLOn_affine
    (A : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ)) (s : Set ((ℝ × ℝ) × ℝ))
    (hA : 0 < nativeAffineDet A) : IsPositivePLOn A s := by
  intro _ _
  exact ⟨univ, Filter.univ_mem, isPositivePiecewiseAffineOn_affine A univ hA⟩

/-- Agreement on the true source preserves local positive affine decompositions. -/
theorem IsPositivePLOn.congr {f g s} (hf : IsPositivePLOn f s) (hfg : EqOn g f s) :
    IsPositivePLOn g s := by
  intro x hx
  obtain ⟨V, hV, hp⟩ := hf x hx
  refine ⟨V ∩ s, inter_mem hV self_mem_nhdsWithin, ?_⟩
  exact (hp.mono inter_subset_left).congr fun _ hy => hfg hy.2

/-- Positive affine decompositions on a finite closed polyhedral cover glue on the actual coordinate source. -/
theorem isPositivePLOn_of_finite_polyhedral_cover {ι : Type*} [Finite ι]
    {f : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ)} {s : Set ((ℝ × ℝ) × ℝ)}
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hs : s ⊆ ⋃ i, C i) (hf : ∀ i, IsPositivePLOn f (s ∩ C i)) : IsPositivePLOn f s := by
  classical
  let _ := Fintype.ofFinite ι
  intro x hx
  have key (i : ι) : ∃ U ∈ 𝓝 x, IsPositivePiecewiseAffineOn f (s ∩ C i ∩ U) := by
    by_cases hxi : x ∈ C i
    · obtain ⟨V, hV, hp⟩ := hf i x ⟨hx, hxi⟩
      obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
      exact ⟨U, hU, hp.mono fun y hy => hUV ⟨hy.2, hy.1⟩⟩
    · refine ⟨(C i)ᶜ, (hC i).isClosed.isOpen_compl.mem_nhds hxi, ?_⟩
      have hp := isPositivePiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ ((ℝ × ℝ) × ℝ)) ∅
        (by rw [nativeAffineDet_id]; norm_num)
      refine (hp.congr fun _ h => h.elim).mono ?_
      intro y hy
      exact hy.2 hy.1.2
  choose U hU hp using key
  choose n D A hD hcov he hpos using hp
  refine ⟨s ∩ ⋂ i, U i, inter_mem_nhdsWithin s (Filter.iInter_mem.mpr hU), ?_⟩
  refine isPositivePiecewiseAffineOn_of_finite (ι := (i : ι) × Fin (n i))
    (C := fun ij => D ij.1 ij.2 ∩ C ij.1) (A := fun ij => A ij.1 ij.2) ?_ ?_ ?_ ?_
  · intro ij
    exact (hD ij.1 ij.2).inter (hC ij.1)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hy.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov i ⟨⟨hy.1, hi⟩, mem_iInter.mp hy.2 i⟩)
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hj, hi⟩
  · intro ij y hy
    exact he ij.1 ij.2 ⟨⟨⟨hy.1.1, hy.2.2⟩, mem_iInter.mp hy.1.2 ij.1⟩, hy.2.1⟩
  · intro ij
    exact hpos ij.1 ij.2

end TauCeti.FigureEight
