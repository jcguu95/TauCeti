/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryInverseBranches

/-!
# Finite polyhedral gluing in native real model coordinates

The actual native inverse charts use finitely many original convex polyhedra.
PL formulas on their traces glue to a PL map on the whole coordinate domain.
Closed cells missing a point are excluded on a neighborhood; the remaining
finite affine decompositions are intersected with their original cells.
-/

@[expose] public noncomputable section

open Topology Set Filter

namespace TauCeti.FigureEight

/-- PL maps on the traces of a finite original convex-polyhedron cover glue in the actual real
three-dimensional model. -/
theorem isPLOn_of_finite_polyhedral_cover {ι : Type*} [Finite ι]
    {f : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ)} {s : Set ((ℝ × ℝ) × ℝ)}
    (C : ι → Set ((ℝ × ℝ) × ℝ)) (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (hs : s ⊆ ⋃ i, C i) (hf : ∀ i, TauCeti.IsPLOn f (s ∩ C i)) : TauCeti.IsPLOn f s := by
  classical
  let _ := Fintype.ofFinite ι
  rw [TauCeti.isPLOn_iff]
  intro x hx
  have key (i : ι) : ∃ U ∈ 𝓝 x, TauCeti.IsPiecewiseAffineOn f (s ∩ C i ∩ U) := by
    by_cases hxi : x ∈ C i
    · have hfi := hf i
      rw [TauCeti.isPLOn_iff] at hfi
      obtain ⟨V, hV, hpa⟩ := hfi x ⟨hx, hxi⟩
      obtain ⟨U, hU, hUV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
      exact ⟨U, hU, hpa.mono fun y hy => hUV ⟨hy.2, hy.1⟩⟩
    · refine ⟨(C i)ᶜ, (hC i).isClosed.isOpen_compl.mem_nhds hxi, ?_⟩
      refine ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ _ (f x)) ∅).congr fun _ h => h.elim).mono ?_
      intro y hy
      exact hy.2 hy.1.2
  choose U hU hpa using key
  have hdata := fun i => (TauCeti.isPiecewiseAffineOn_iff.mp (hpa i))
  choose n D A hD hcov he using hdata
  refine ⟨s ∩ ⋂ i, U i, inter_mem_nhdsWithin s (Filter.iInter_mem.mpr hU), ?_⟩
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := (i : ι) × Fin (n i))
    (C := fun ij => D ij.1 ij.2 ∩ C ij.1) (A := fun ij => A ij.1 ij.2) ?_ ?_ ?_
  · intro ij
    exact (hD ij.1 ij.2).inter (hC ij.1)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hy.1)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov i ⟨⟨hy.1, hi⟩, mem_iInter.mp hy.2 i⟩)
    exact mem_iUnion.mpr ⟨⟨i, j⟩, hj, hi⟩
  · intro ij y hy
    exact he ij.1 ij.2 ⟨⟨⟨hy.1.1, hy.2.2⟩, mem_iInter.mp hy.1.2 ij.1⟩, hy.2.1⟩

end TauCeti.FigureEight
