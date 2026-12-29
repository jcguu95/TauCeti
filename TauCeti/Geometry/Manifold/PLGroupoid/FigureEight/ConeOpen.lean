/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.ConeIdentification

/-!
# Open native vertex cones in the original tetrahedra

The disjoint-union topology of the actual vertex cones agrees with their open
inclusion in the original simplex, before quotienting by the original faces.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Each deleted-vertex cone is open in the same original native simplex. -/
theorem isOpen_vertexCone (i : Fin 4) : IsOpen (vertexCone i) :=
  (isOpen_lt continuous_const (Convexity.StdSimplex.continuous_weights_apply ℝ i)).inter
    (isOpen_lt (Convexity.StdSimplex.continuous_weights_apply ℝ i) continuous_const)

/-- The actual disjoint native cones include in the original simplex. -/
def coneSigmaInclusion (x : Σ i : Fin 4, vertexCone i) :
    Convexity.StdSimplex ℝ (Fin 4) := x.2.val

/-- The original simplex inclusion is continuous on each actual native cone. -/
theorem continuous_coneSigmaInclusion : Continuous coneSigmaInclusion :=
  continuous_sigma fun _ => continuous_subtypeVal

/-- Disjointness of actual original vertex cones makes their native inclusion injective. -/
theorem coneSigmaInclusion_injective : Function.Injective coneSigmaInclusion := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change x.val = y.val at h
  have hij : i = j := by
    by_contra hn
    have hd := Set.disjoint_left.mp (vertexCone_disjoint i j hn)
    exact hd x.property (h.symm ▸ y.property)
  subst j
  have hxy : x = y := Subtype.ext h
  subst y
  rfl

/-- Each native cone is open, so the actual disjoint-union inclusion is an open map. -/
theorem isOpenMap_coneSigmaInclusion : IsOpenMap coneSigmaInclusion := by
  apply isOpenMap_sigma.mpr
  intro i
  exact (isOpen_vertexCone i).isOpenMap_subtypeVal

/-- The actual disjoint union of the four cones is an open subspace of the original simplex. -/
theorem isOpenEmbedding_coneSigmaInclusion : IsOpenEmbedding coneSigmaInclusion :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_coneSigmaInclusion
    coneSigmaInclusion_injective isOpenMap_coneSigmaInclusion

end TauCeti.FigureEight
