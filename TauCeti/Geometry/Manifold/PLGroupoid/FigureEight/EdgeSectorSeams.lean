/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EdgeSectorHomeomorph

/-!
# Native edge-sector coordinate compatibility across the prescribed face maps

The actual ordered endpoint coordinates remain fixed under each crossing. The
exit and entry weights swap, so the native plane unfoldings agree precisely on
the original glued face, including the final-to-first sector crossing.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The actual affine vertex permutation for crossing a prescribed native sector's exit face. -/
def edgeSectorCrossPermutation (c : Fin 2) (n : Fin 6) : Equiv.Perm (Fin 4) :=
  let s := edgeCycleSector c n
  let g := otherFace s.2.1 s.2.2.1 s.2.2.2
  if s.1 then (facePerm (targetFace g)).symm else facePerm g

/-- The prescribed next native sector retains endpoints and swaps the two transverse face slots. -/
theorem edgeSectorOrder_cross (c : Fin 2) (n : Fin 6) (k : Fin 4) :
    edgeSectorOrder c (n + 1) k =
      edgeSectorCrossPermutation c n (edgeSectorOrder c n (Equiv.swap 2 3 k)) := by
  revert c n k
  decide

/-- Crossing a native sector's exit face moves to the other original tetrahedron. -/
theorem edgeCycleSector_cross_bool (c : Fin 2) (n : Fin 6) :
    (edgeCycleSector c (n + 1)).1 = !(edgeCycleSector c n).1 := by
  revert c n
  decide

/-- The actual native simplex point transported by the prescribed exit-face permutation. -/
def edgeSectorCrossSimplex (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) : Convexity.StdSimplex ℝ (Fin 4) :=
  x.map (edgeSectorCrossPermutation c n)

/-- Each prescribed exit crossing transports the native simplex weights by its actual permutation.
-/
theorem edgeSectorCrossSimplex_weights (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (edgeSectorCrossSimplex c n x).weights (edgeSectorCrossPermutation c n i) = x.weights i :=
  Finsupp.mapDomain_apply_of_injective (edgeSectorCrossPermutation c n).injective x.weights i

/-- The actual next sector retains ordered endpoint weights and swaps entry and exit face weights.
-/
theorem edgeSectorCrossSimplex_orderedWeights (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (k : Fin 4) :
    edgeSectorOrderedWeights c (n + 1) (edgeSectorCrossSimplex c n x) k =
      edgeSectorOrderedWeights c n x (Equiv.swap 2 3 k) := by
  change (edgeSectorCrossSimplex c n x).weights (edgeSectorOrder c (n + 1) k) = _
  rw [edgeSectorOrder_cross, edgeSectorCrossSimplex_weights]
  rfl

/-- The actual longitudinal and plane fan coordinates agree on every prescribed glued exit face. -/
theorem edgeSectorCrossSimplex_coordinates (c : Fin 2) (n : Fin 6)
    (x : Convexity.StdSimplex ℝ (Fin 4)) (onFace : edgeSectorOrderedWeights c n x 2 = 0) :
    edgeSectorCoordinates c n x =
      edgeSectorCoordinates c (n + 1) (edgeSectorCrossSimplex c n x) := by
  apply Prod.ext
  · change edgeSectorOrderedWeights c n x 0 - edgeSectorOrderedWeights c n x 1 =
      edgeSectorOrderedWeights c (n + 1) (edgeSectorCrossSimplex c n x) 0 -
        edgeSectorOrderedWeights c (n + 1) (edgeSectorCrossSimplex c n x) 1
    rw [edgeSectorCrossSimplex_orderedWeights, edgeSectorCrossSimplex_orderedWeights]
    rfl
  · change edgeFanLinearMap n ![edgeSectorOrderedWeights c n x 2, edgeSectorOrderedWeights c n x 3]
    =
      edgeFanLinearMap (n + 1) ![edgeSectorOrderedWeights c (n + 1) (edgeSectorCrossSimplex c n x)
        2,
        edgeSectorOrderedWeights c (n + 1) (edgeSectorCrossSimplex c n x) 3]
    rw [edgeSectorCrossSimplex_orderedWeights, edgeSectorCrossSimplex_orderedWeights]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, onFace]
    exact edgeFanLinear_seam n (edgeSectorOrderedWeights c n x 3)

/-- All prescribed exit-face transports are continuous on the original native simplex. -/
theorem continuous_edgeSectorCrossSimplex (c : Fin 2) (n : Fin 6) :
    Continuous (edgeSectorCrossSimplex c n) := Convexity.StdSimplex.continuous_map ℝ _

end TauCeti.FigureEight
