/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.InteriorModel

/-!
# The actual family of native interior open partial charts

Each index records its original body, face or edge source and an actual point
of that source. This supplies the required inhabited coordinate image without
assuming that every parameter choice gives a nonempty native tube.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

local instance : Nonempty NativeHalfSpace := ⟨⟨0, by norm_num⟩⟩

/-- Original native interior chart parameters together with an actual source point. -/
inductive NativeInteriorIndex where
  | body (b : Bool) (q : CoreBody b)
  | face (f : Fin 4) (δ : ℝ) (q : CoreFaceTube f δ)
  | edge (c : Fin 2) (δ l r : ℝ)
      (hl : -(1 / 2) < l) (hr : r < 1 / 2) (q : CoreEdgeTube c δ l r)

/-- The exact original native source recorded by an interior index. -/
def nativeInteriorSource : NativeInteriorIndex → Set CompactCore
  | .body b _ => CoreBody b
  | .face f δ _ => CoreFaceTube f δ
  | .edge c δ l r _ _ _ => CoreEdgeTube c δ l r

/-- The exact common-model image of the original native interior chart. -/
def nativeInteriorTarget : NativeInteriorIndex → Set NativeHalfSpace
  | .body _ _ => planeModelRegion strictBodyPlaneRegion
  | .face _ δ _ => planeModelRegion (faceTubePlaneRegion δ)
  | .edge _ δ l r _ _ _ => planeModelRegion (edgeTubePlaneRegion δ l r)

/-- Each native interior index retains its actual source point. -/
def nativeInteriorPoint : (i : NativeInteriorIndex) → nativeInteriorSource i
  | .body _ q => q
  | .face _ _ q => q
  | .edge _ _ _ _ _ _ q => q

/-- The actual native source-to-model homeomorphism recorded by each interior index. -/
def nativeInteriorHomeomorph : (i : NativeInteriorIndex) → nativeInteriorSource i ≃ₜ
    nativeInteriorTarget i
  | .body b _ => coreBodyModelHomeomorph b
  | .face f δ _ => coreFaceModelHomeomorph f δ
  | .edge c δ l r hl hr _ => coreEdgeModelHomeomorph c δ l r hl hr

/-- Every recorded actual native interior source is open in the same compact core. -/
theorem isOpen_nativeInteriorSource (i : NativeInteriorIndex) : IsOpen (nativeInteriorSource i) :=
    by
  cases i with
  | body b _ => exact isOpen_coreBody b
  | face f δ _ => exact isOpen_coreFaceTube f δ
  | edge c δ l r _ _ _ => exact isOpen_coreEdgeTube c δ l r

/-- Every actual recorded native interior coordinate image is open in the common model. -/
theorem isOpen_nativeInteriorTarget (i : NativeInteriorIndex) : IsOpen (nativeInteriorTarget i) :=
    by
  cases i with
  | body _ _ => exact isOpen_planeModelRegion _ isOpen_strictBodyPlaneRegion
  | face _ δ _ => exact isOpen_planeModelRegion _ (isOpen_faceTubePlaneRegion δ)
  | edge _ δ l r _ _ _ => exact isOpen_planeModelRegion _ (isOpen_edgeTubePlaneRegion δ l r)

/-- Every actual native interior source avoids the genuine truncation boundary. -/
theorem nativeInteriorSource_not_mem_Truncation (i : NativeInteriorIndex) (q : nativeInteriorSource
    i) :
    q.val ∉ TruncationLocus := by
  cases i with
  | body _ _ => exact q.property.2
  | face f δ _ => exact coreFaceTube_not_mem_TruncationLocus f δ q
  | edge c δ l r hl hr _ => exact coreEdgeTube_not_mem_TruncationLocus c δ l r hl hr q

/-- Every actual native interior homeomorphism value has strictly positive model height. -/
theorem nativeInteriorHomeomorph_height_pos (i : NativeInteriorIndex) (q : nativeInteriorSource i) :
    0 < (nativeInteriorHomeomorph i q).val.val.2 := by
  cases i with
  | body b _ => exact coreBodyModel_height_pos b q
  | face f δ _ => exact coreFaceModel_height_pos f δ q
  | edge c δ l r hl hr _ => exact coreEdgeModel_height_pos c δ l r hl hr q

/-- The recorded native coordinate image is inhabited by its actual original source point. -/
theorem nativeInteriorTarget_nonempty (i : NativeInteriorIndex) : Nonempty (nativeInteriorTarget i)
    :=
  ⟨nativeInteriorHomeomorph i (nativeInteriorPoint i)⟩

/-- The genuine native interior open partial chart on its original compact-core source. -/
def nativeInteriorChart (i : NativeInteriorIndex) : OpenPartialHomeomorph CompactCore
    NativeHalfSpace := by
  letI : Nonempty (nativeInteriorTarget i) := nativeInteriorTarget_nonempty i
  exact nativeChartFromHomeomorph (isOpen_nativeInteriorSource i) (isOpen_nativeInteriorTarget i)
    (nativeInteriorHomeomorph i)

/-- The actual extended native interior chart has exactly its original source. -/
theorem nativeInteriorChart_source (i : NativeInteriorIndex) :
    (nativeInteriorChart i).source = nativeInteriorSource i := by
  let : Nonempty (nativeInteriorTarget i) := nativeInteriorTarget_nonempty i
  exact nativeChartFromHomeomorph_source _ _ _

/-- The actual extended native interior chart has exactly its genuine coordinate image. -/
theorem nativeInteriorChart_target (i : NativeInteriorIndex) :
    (nativeInteriorChart i).target = nativeInteriorTarget i := by
  let : Nonempty (nativeInteriorTarget i) := nativeInteriorTarget_nonempty i
  exact nativeChartFromHomeomorph_target _ _ _

/-- On its true source the native interior chart retains the actual original homeomorphism values.
-/
theorem nativeInteriorChart_apply (i : NativeInteriorIndex) (q : nativeInteriorSource i) :
    nativeInteriorChart i q.val = (nativeInteriorHomeomorph i q).val := by
  let : Nonempty (nativeInteriorTarget i) := nativeInteriorTarget_nonempty i
  exact nativeChartFromHomeomorph_apply _ _ _ q

/-- Native interior chart values stay strictly above the model frontier on the actual source. -/
theorem nativeInteriorChart_height_pos (i : NativeInteriorIndex) (q : CompactCore)
    (hq : q ∈ (nativeInteriorChart i).source) : 0 < (nativeInteriorChart i q).val.2 := by
  rw [nativeInteriorChart_source] at hq
  rw [nativeInteriorChart_apply i ⟨q, hq⟩]
  exact nativeInteriorHomeomorph_height_pos i ⟨q, hq⟩

/-- No actual point of a native interior chart source is a truncation point. -/
theorem nativeInteriorChart_not_mem_Truncation (i : NativeInteriorIndex) (q : CompactCore)
    (hq : q ∈ (nativeInteriorChart i).source) : q ∉ TruncationLocus := by
  rw [nativeInteriorChart_source] at hq
  exact nativeInteriorSource_not_mem_Truncation i ⟨q, hq⟩

/-- The recorded native interior family covers every actual point outside the truncation boundary.
-/
theorem nativeInteriorChart_cover (q : CompactCore) (hq : q ∉ TruncationLocus) :
    ∃ i : NativeInteriorIndex, q ∈ (nativeInteriorChart i).source := by
  rcases coreWithoutTruncation_chart_cover q hq with h | h | h
  · obtain ⟨b, hb⟩ := h
    exact ⟨.body b ⟨q, hb⟩, by rw [nativeInteriorChart_source]; exact hb⟩
  · obtain ⟨f, δ, _, _, hf⟩ := h
    exact ⟨.face f δ ⟨q, hf⟩, by rw [nativeInteriorChart_source]; exact hf⟩
  · obtain ⟨c, δ, l, r, _, _, hl, hr, hc⟩ := h
    exact ⟨.edge c δ l r hl hr ⟨q, hc⟩, by rw [nativeInteriorChart_source]; exact hc⟩

end TauCeti.FigureEight
