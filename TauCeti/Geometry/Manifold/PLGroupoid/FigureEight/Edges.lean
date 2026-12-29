/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The two actual edge cycles

Forgetting the ordered sector's entry face and endpoint order gives the physical
edge of one of the two tetrahedra. The two cycles below partition all twelve
physical edges, and their six-sector returns retain the ordered endpoints.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- A physical edge records its tetrahedron and its unordered pair of vertices. -/
def sectorEdge (s : Sector) : Bool × Finset (Fin 4) :=
  (s.1, {s.2.1, s.2.2.1})

/-- The two representative oriented edge sectors in the original first tetrahedron. -/
def edgeCycleRepresentative (c : Fin 2) : Sector :=
  if c = 0 then (false, 0, 1, 2) else (false, 0, 3, 1)

/-- The six sectors of either prescribed edge cycle, in their crossing order. -/
def edgeCycleSector (c : Fin 2) (n : Fin 6) : Sector :=
  sectorStep^[n.val] (edgeCycleRepresentative c)

/-- Each cycle contains six different physical edges of the two tetrahedra. -/
theorem edgeCycleSector_edge_injective (c : Fin 2) :
    Function.Injective (fun n => sectorEdge (edgeCycleSector c n)) := by
  revert c
  decide

/-- The two six-sector cycles have no physical edge in common. -/
theorem edgeCycleSector_edge_disjoint (n m : Fin 6) :
    sectorEdge (edgeCycleSector 0 n) ≠ sectorEdge (edgeCycleSector 1 m) := by
  revert n m
  decide

/-- Every actual edge of either tetrahedron occurs in one of the two six-sector cycles. -/
theorem edgeCycleSector_edge_cover (b : Bool) (i j : Fin 4) (hij : i ≠ j) :
    ∃ c : Fin 2, ∃ n : Fin 6, sectorEdge (edgeCycleSector c n) = (b, {i, j}) := by
  revert b i j
  decide

/-- Both representative cycles return with their ordered endpoints and entry face intact. -/
theorem edgeCycleRepresentative_return (c : Fin 2) :
    sectorStep^[6] (edgeCycleRepresentative c) = edgeCycleRepresentative c := by
  revert c
  decide

/-- The vertex omitted by an inherited face is sent to the omitted vertex of its paired face. -/
theorem facePerm_missing_face (f : Fin 4) : facePerm f f = targetFace f := by
  revert f
  decide

/-- Each prescribed face permutation reverses the induced tetrahedron boundary orientation. -/
theorem facePerm_sign (f : Fin 4) : Equiv.Perm.sign (facePerm f) = -1 := by
  revert f
  decide

end TauCeti.FigureEight
