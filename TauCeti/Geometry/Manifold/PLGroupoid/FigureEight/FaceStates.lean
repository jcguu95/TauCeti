/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.Original

/-!
# Finite native coordinate states for original face paths

A state retains the original tetrahedron and one permutation of the four native
barycentric coordinates. Each admissible state edge uses one of the prescribed
face permutations and a fixed original zero-coordinate condition.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The 48 native coordinate states in the two original tetrahedra. -/
abbrev FaceState := Bool × Equiv.Perm (Fin 4)

/-- Evaluate a finite coordinate state in the same original native two-simplex carrier. -/
def faceStatePoint (a : FaceState) (x : Convexity.StdSimplex ℝ (Fin 4)) : OriginalPieces :=
  (a.1, x.map a.2)

/-- A state point reads precisely the original barycentric coordinate at its permuted vertex. -/
theorem faceStatePoint_weights (a : FaceState) (x : Convexity.StdSimplex ℝ (Fin 4)) (i : Fin 4) :
    (faceStatePoint a x).2.weights (a.2 i) = x.weights i :=
  Finsupp.mapDomain_apply_of_injective a.2.injective x.weights i

/-- Each fixed native coordinate state is continuous on the same original simplex. -/
theorem continuous_faceStatePoint (a : FaceState) : Continuous (faceStatePoint a) :=
  continuous_const.prodMk (Convexity.StdSimplex.continuous_map ℝ a.2)

/-- A prescribed face transition between finite states, retaining its original zero-coordinate test. -/
inductive FaceStateIdentification (R : Finset (Fin 4)) : FaceState → FaceState → Prop
  | glue (f : Fin 4) (e : Equiv.Perm (Fin 4)) (onFace : e.symm f ∈ R) :
      FaceStateIdentification R (false, e) (true, e.trans (facePerm f))

/-- Every admissible finite state edge is an actual prescribed original native face identification. -/
theorem faceStateIdentification_original (R : Finset (Fin 4))
    (x : Convexity.StdSimplex ℝ (Fin 4)) (hx : ∀ i ∈ R, x.weights i = 0)
    {a b : FaceState} (h : FaceStateIdentification R a b) :
    OriginalFaceIdentification (faceStatePoint a x) (faceStatePoint b x) := by
  cases h with
  | glue f e onFace =>
    have hp : x.map (e.trans (facePerm f)) = simplexFaceMap f (x.map e) :=
      Convexity.StdSimplex.map_comp x e (facePerm f)
    change OriginalFaceIdentification (false, x.map e) (true, x.map (e.trans (facePerm f)))
    rw [hp]
    apply OriginalFaceIdentification.glue f
    · have hw := faceStatePoint_weights (false, e) x (e.symm f)
      simp only [faceStatePoint, Equiv.apply_symm_apply] at hw
      exact hw.trans (hx _ onFace)
    · exact simplexFaceMap_weights f (x.map e)

/-- Every admissible finite state-equivalence path is a path in the same original native quotient. -/
theorem faceStateEqvGen_original (R : Finset (Fin 4)) (x : Convexity.StdSimplex ℝ (Fin 4))
    (hx : ∀ i ∈ R, x.weights i = 0) {a b : FaceState}
    (h : Relation.EqvGen (FaceStateIdentification R) a b) :
    Relation.EqvGen OriginalFaceIdentification (faceStatePoint a x) (faceStatePoint b x) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (faceStateIdentification_original R x hx h)
  | refl => exact Relation.EqvGen.refl _
  | symm a b h ih => exact ih.symm
  | trans a b c hab hbc ihab ihbc => exact Relation.EqvGen.trans _ _ _ ihab ihbc

end TauCeti.FigureEight
