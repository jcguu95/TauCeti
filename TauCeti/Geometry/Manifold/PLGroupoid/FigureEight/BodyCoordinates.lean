/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BodyTopology
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeSectorHomeomorph

/-!
# Genuine native simplex-interior plane coordinates

The native affine edge-sector coordinate formulas restrict to homeomorphisms
from the positive standard simplex onto open three-dimensional affine regions.
The formulas retain the actual original simplex, without transporting its PL
structure through a non-affine radial comparison.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual open affine coordinate image of a positive native simplex. -/
def bodyPlaneRegion (n : Fin 6) : Set (ℝ × (Fin 2 → ℝ)) :=
  {q | ∀ k, 0 < edgeSectorRecoveredWeights n q k}

/-- Positive native inverse-weight inequalities define an open coordinate region. -/
theorem isOpen_bodyPlaneRegion (n : Fin 6) : IsOpen (bodyPlaneRegion n) := by
  have he : bodyPlaneRegion n = ⋂ k : Fin 4, {q | 0 < edgeSectorRecoveredWeights n q k} := by
    ext q; simp [bodyPlaneRegion]
  rw [he]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
    ((continuous_apply k).comp (continuous_edgeSectorRecoveredWeights n))

/-- Native positive simplex coordinates belong to the actual open plane region. -/
theorem positiveTetrahedron_coordinates_mem (c : Fin 2) (n : Fin 6) (x : positiveTetrahedron) :
    edgeSectorCoordinates c n x.val ∈ bodyPlaneRegion n := by
  intro k
  rw [edgeSectorCoordinates_recover]
  exact x.property (edgeSectorOrder c n k)

/-- The native inverse simplex of a positive plane-region point has positive original vertex
weights. -/
theorem bodyPlaneRegion_simplex_mem (c : Fin 2) (n : Fin 6) (q : bodyPlaneRegion n) :
    edgeSectorSimplex c n ⟨q.val, fun k => (q.property k).le⟩ ∈ positiveTetrahedron := by
  intro i
  obtain ⟨k, rfl⟩ := (edgeSectorOrder_bijective c n).2 i
  change 0 < edgeSectorOrderedWeights c n (edgeSectorSimplex c n _) k
  rw [edgeSectorSimplex_orderedWeights]
  exact q.property k

/-- The actual native positive simplex is homeomorphic to its open affine coordinate region. -/
def positiveSimplexPlaneHomeomorph (c : Fin 2) (n : Fin 6) : positiveTetrahedron ≃ₜ bodyPlaneRegion
    n where
  toFun x := ⟨edgeSectorCoordinates c n x.val, positiveTetrahedron_coordinates_mem c n x⟩
  invFun q := ⟨edgeSectorSimplex c n ⟨q.val, fun k => (q.property k).le⟩,
    bodyPlaneRegion_simplex_mem c n q⟩
  left_inv x := by
    apply Subtype.ext
    apply edgeSectorCoordinates_injective c n
    exact edgeSectorSimplex_coordinates c n _
  right_inv q := Subtype.ext (edgeSectorSimplex_coordinates c n _)
  continuous_toFun := ((continuous_edgeSectorCoordinates c n).comp continuous_subtypeVal).subtype_mk
    _
  continuous_invFun := ((continuous_edgeSectorSimplex c n).comp
    (continuous_subtypeVal.subtype_mk (fun q => fun k => (q.property k).le))).subtype_mk _

end TauCeti.FigureEight
