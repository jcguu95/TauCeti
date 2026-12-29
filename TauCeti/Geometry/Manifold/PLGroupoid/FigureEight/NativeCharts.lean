/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryScale

/-!
# Actual native open partial boundary charts

The genuine homeomorphisms between open subspaces extend by the standard
Mathlib open-embedding constructions. Their source, target and values on the
source retain the actual native compact quotient and existing half-space model.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

local instance : Nonempty NativeHalfSpace := ⟨⟨0, by norm_num⟩⟩

/-- Extend a genuine open-subspace homeomorphism to its native open partial chart. -/
def nativeChartFromHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} [Nonempty t] (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t) :
    OpenPartialHomeomorph X Y := by
  letI : Nonempty Y := ⟨(Classical.arbitrary t).val⟩
  exact (e.transOpenPartialHomeomorph
    (ht.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : t → Y))).liftOpenEmbedding
      hs.isOpenEmbedding_subtypeVal

/-- The extended native chart has exactly the genuine original open source. -/
theorem nativeChartFromHomeomorph_source {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} [Nonempty t] (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t) :
    (nativeChartFromHomeomorph hs ht e).source = s := by
  simp [nativeChartFromHomeomorph]

/-- The extended native chart has exactly the genuine original open coordinate image. -/
theorem nativeChartFromHomeomorph_target {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} [Nonempty t] (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t) :
    (nativeChartFromHomeomorph hs ht e).target = t := by
  simp [nativeChartFromHomeomorph]

/-- On its actual original source the extended native chart agrees with the genuine subspace
homeomorphism. -/
theorem nativeChartFromHomeomorph_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} [Nonempty t] (hs : IsOpen s) (ht : IsOpen t) (e : s ≃ₜ t) (q : s) :
    nativeChartFromHomeomorph hs ht e q.val = (e q).val := by
  letI : Nonempty Y := ⟨(e q).val⟩
  rw [nativeChartFromHomeomorph, OpenPartialHomeomorph.liftOpenEmbedding_apply]
  rfl

/-- Every actual rectangular boundary image in the existing half-space is inhabited. -/
theorem boundaryModelRegion_nonempty (a b : ℝ) : Nonempty (boundaryModelRegion a b) := by
  refine ⟨⟨⟨((a + 1 / 2, b + 2), 0), by norm_num⟩, ?_⟩⟩
  constructor
  · norm_num
  · rw [torusLocalChart_target]
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

/-- Every genuine native-scaled rectangular boundary image is inhabited. -/
theorem boundaryScaledRegion_nonempty (a b : ℝ) : Nonempty (boundaryScaledRegion a b) := by
  let : Nonempty (boundaryModelRegion a b) := boundaryModelRegion_nonempty a b
  exact ⟨(boundaryScaleHomeomorph.image (boundaryModelRegion a b)) (Classical.arbitrary _)⟩

/-- The actual native compact-core boundary chart into the existing half-space model. -/
def coreBoundaryChart (a b : ℝ) : OpenPartialHomeomorph CompactCore NativeHalfSpace := by
  letI : Nonempty (boundaryScaledRegion a b) := boundaryScaledRegion_nonempty a b
  exact nativeChartFromHomeomorph (isOpen_coreBoundaryTube a b) (isOpen_boundaryScaledRegion a b)
    (coreBoundaryScaledHomeomorph a b)

/-- The actual native boundary chart retains exactly its original open tube source. -/
theorem coreBoundaryChart_source (a b : ℝ) : (coreBoundaryChart a b).source = CoreBoundaryTube a b
    := by
  let : Nonempty (boundaryScaledRegion a b) := boundaryScaledRegion_nonempty a b
  exact nativeChartFromHomeomorph_source _ _ _

/-- The actual native boundary chart retains exactly its genuine open half-space image. -/
theorem coreBoundaryChart_target (a b : ℝ) : (coreBoundaryChart a b).target = boundaryScaledRegion a
    b := by
  let : Nonempty (boundaryScaledRegion a b) := boundaryScaledRegion_nonempty a b
  exact nativeChartFromHomeomorph_target _ _ _

/-- Every genuine truncation point lies in an actual native open partial boundary chart. -/
theorem truncation_boundaryChart_cover (q : CompactCore) (hq : q ∈ TruncationLocus) :
    ∃ i j : Bool, q ∈ (coreBoundaryChart (torusHorizontalCut i) (torusVerticalCut j)).source := by
  obtain ⟨i, j, h⟩ := truncation_boundaryTube_cover q hq
  exact ⟨i, j, by rw [coreBoundaryChart_source]; exact h⟩

/-- On the genuine source, the native boundary chart meets the model frontier exactly at truncation
points. -/
theorem coreBoundaryChart_frontier_iff (a b : ℝ) (q : CompactCore) (hq : q ∈ CoreBoundaryTube a b) :
    TauCeti.modelWithCornersHalfSpace (ℝ × ℝ) (coreBoundaryChart a b q) ∈
      frontier (range (TauCeti.modelWithCornersHalfSpace (ℝ × ℝ))) ↔ q ∈ TruncationLocus := by
  let : Nonempty (boundaryScaledRegion a b) := boundaryScaledRegion_nonempty a b
  have he : coreBoundaryChart a b q = (coreBoundaryScaledHomeomorph a b ⟨q, hq⟩).val :=
    nativeChartFromHomeomorph_apply (isOpen_coreBoundaryTube a b) (isOpen_boundaryScaledRegion a b)
      (coreBoundaryScaledHomeomorph a b) ⟨q, hq⟩
  rw [he]
  exact coreBoundaryScaledHomeomorph_frontier_iff a b ⟨q, hq⟩

end TauCeti.FigureEight
