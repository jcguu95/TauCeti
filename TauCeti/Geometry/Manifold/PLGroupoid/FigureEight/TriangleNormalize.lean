/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.BoundaryCorners
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Canonical representatives for the actual boundary quotient

Every upper edge is transported through its prescribed original face to a lower
triangle. Actual corner paths then select the half-open rectangle representatives.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- A unit weight in the ordered native triangle is its corresponding vertex. -/
theorem triangle_eq_single_of_weight_one (z : Convexity.StdSimplex ℝ (Fin 3))
    (a : Fin 3) (ha : z.weights a = 1) : z = Convexity.StdSimplex.single a := by
  have hs : z.weights 0 + z.weights 1 + z.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using z.total_of_fintype
  have h0 := z.weights_nonneg 0
  have h1 := z.weights_nonneg 1
  have h2 := z.weights_nonneg 2
  apply Convexity.StdSimplex.ext
  ext j
  fin_cases a <;> norm_num at ha <;> fin_cases j <;> simp <;> linarith

/-- A lower ordered triangle point is canonical unless it is an original corner. -/
theorem triangle_false_canonical_or_vertex (z : Convexity.StdSimplex ℝ (Fin 3)) :
    triangleCanonical false z ∨ ∃ a, z = Convexity.StdSimplex.single a := by
  by_cases h1 : z.weights 1 < 1
  · by_cases h2 : z.weights 2 < 1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨2, triangle_eq_single_of_weight_one z 2
        (le_antisymm (z.weights_apply_le_one 2) (le_of_not_gt h2))⟩
  · exact Or.inr ⟨1, triangle_eq_single_of_weight_one z 1
      (le_antisymm (z.weights_apply_le_one 1) (le_of_not_gt h1))⟩

/-- The original native vertex weight of an ordered transverse triangle coordinate. -/
theorem tileTriangleMap_weights_vertex (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) (a : Fin 3) :
    (tileTriangleMap b i z).val.weights (tileVertex b i a) = (1 : ℝ) / 4 * z.weights a := by
  change (boundaryTriangleMap i (z.map (tileVertexLink b i))).weights (tileVertex b i a) = _
  rw [boundaryTriangleMap_other i _ _ (tileVertex_ne b i a)]
  congr 1
  exact Finsupp.mapDomain_apply_of_injective
    (fun _ _ h => tileVertex_injective b i (congrArg Subtype.val h)) z.weights a

/-- The missing target face is the prescribed involutive face-index permutation. -/
theorem facePerm_missing (f : Fin 4) : facePerm f f = targetFace f := by
  revert f
  decide

/-- The inverse prescribed affine map transports a target simplex weight back to the source. -/
theorem simplexInverseFaceMap_weights (f : Fin 4) (x : Convexity.StdSimplex ℝ (Fin 4))
    (k : Fin 4) : (x.map (facePerm f).symm).weights k = x.weights (facePerm f k) := by
  simpa only [Convexity.StdSimplex.map, Equiv.symm_apply_apply] using
    Finsupp.mapDomain_apply_of_injective (facePerm f).symm.injective
    x.weights (facePerm f k)

/-- The inverse of a prescribed original face map on its actual native truncation triangle. -/
def boundaryInverseFaceMap (f i : Fin 4) (x : truncationFace i) :
    truncationFace ((facePerm f).symm i) :=
  ⟨x.val.map (facePerm f).symm, by
    change (x.val.map (facePerm f).symm).weights ((facePerm f).symm i) = 3 / 4
    rw [simplexInverseFaceMap_weights, Equiv.apply_symm_apply]
    exact x.property⟩

/-- Each target boundary-side point is identified with its actual inverse original-face image. -/
theorem boundaryInverseFaceMap_glue (f i : Fin 4) (x : truncationFace i)
    (hx : x.val.weights (facePerm f f) = 0) :
    Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) (true, ⟨i, x⟩) =
    Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
      (false, ⟨(facePerm f).symm i, boundaryInverseFaceMap f i x⟩) := by
  obtain ⟨j, rfl⟩ := (facePerm f).surjective i
  let y : truncationFace j := ⟨x.val.map (facePerm f).symm, by
    change (x.val.map (facePerm f).symm).weights j = 3 / 4
    rw [simplexInverseFaceMap_weights]
    exact x.property⟩
  have hg : BoundaryFaceIdentification (false, ⟨j, y⟩) (true, ⟨facePerm f j, x⟩) := by
    apply BoundaryFaceIdentification.glue f
    · change (x.val.map (facePerm f).symm).weights f = 0
      rw [simplexInverseFaceMap_weights]
      exact hx
    · intro k
      exact (simplexInverseFaceMap_weights f x.val k).symm
  have he : Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) (false, ⟨j, y⟩) =
      Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) (true, ⟨facePerm f j, x⟩) :=
    Quotient.sound (Relation.EqvGen.rel _ _ hg)
  have hp : ((false, ⟨(facePerm f).symm (facePerm f j),
      boundaryInverseFaceMap f (facePerm f j) x⟩) : BoundaryPieces) = (false, ⟨j, y⟩) := by
    apply Prod.ext
    · rfl
    apply Sigma.ext (Equiv.symm_apply_apply _ _)
    apply (Subtype.heq_iff_coe_eq (fun z => by
      change z.weights ((facePerm f).symm (facePerm f j)) = 3 / 4 ↔ z.weights j = 3 / 4
      rw [Equiv.symm_apply_apply])).mpr
    rfl
  rw [hp]
  exact he.symm

/-- Every lower triangle point has an actual prescribed-side path to a canonical representative. -/
theorem orderedBoundaryPiece_false_normalize (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) :
    ∃ (b : Bool) (j : Fin 4) (y : Convexity.StdSimplex ℝ (Fin 3)), triangleCanonical b y ∧
      Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
        (orderedBoundaryPiece false i z) = Quotient.mk _ (orderedBoundaryPiece b j y) := by
  obtain hz | ⟨a, rfl⟩ := triangle_false_canonical_or_vertex z
  · exact ⟨false, i, z, hz, rfl⟩
  · refine ⟨false, tileRow false (boundaryCornerRow false i (tileVertex false i a)),
      Convexity.StdSimplex.single 0, ?_, orderedBoundaryVertex_canonical false i a⟩
    simp [triangleCanonical]

/-- Every upper triangle point has an actual prescribed-side path to a canonical representative. -/
theorem orderedBoundaryPiece_true_normalize (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) :
    ∃ (b : Bool) (j : Fin 4) (y : Convexity.StdSimplex ℝ (Fin 3)), triangleCanonical b y ∧
      Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
        (orderedBoundaryPiece true i z) = Quotient.mk _ (orderedBoundaryPiece b j y) := by
  by_cases hz : ∀ a, 0 < z.weights a
  · exact ⟨true, i, z, hz, rfl⟩
  · push Not at hz
    obtain ⟨a, ha⟩ := hz
    have haz : z.weights a = 0 := le_antisymm ha (z.weights_nonneg a)
    let x := tileTriangleMap true i z
    let f := targetFace (tileVertex true i a)
    have hf : facePerm f f = tileVertex true i a := by
      rw [facePerm_missing]
      exact Equiv.swap_apply_self _ _ _
    have hx : x.val.weights (facePerm f f) = 0 := by
      rw [hf, tileTriangleMap_weights_vertex, haz, mul_zero]
    let j := (facePerm f).symm i
    let w := boundaryInverseFaceMap f i x
    let y := (tileTriangleHomeomorph false j).symm w
    obtain ⟨b, k, v, hv, he⟩ := orderedBoundaryPiece_false_normalize j y
    refine ⟨b, k, v, hv, ?_⟩
    have hw : tileTriangleMap false j y = w := (tileTriangleHomeomorph false j).apply_symm_apply w
    have hg := boundaryInverseFaceMap_glue f i x hx
    change Quotient.mk _ (orderedBoundaryPiece true i z) = Quotient.mk _ (orderedBoundaryPiece b k
      v)
    apply hg.trans
    simpa only [orderedBoundaryPiece, hw] using he

/-- Every native ordered boundary triangle point has an actual canonical representative. -/
theorem orderedBoundaryPiece_normalize (b : Bool) (i : Fin 4)
    (z : Convexity.StdSimplex ℝ (Fin 3)) :
    ∃ (c : Bool) (j : Fin 4) (y : Convexity.StdSimplex ℝ (Fin 3)), triangleCanonical c y ∧
      Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification)
        (orderedBoundaryPiece b i z) = Quotient.mk _ (orderedBoundaryPiece c j y) := by
  cases b
  · exact orderedBoundaryPiece_false_normalize i z
  · exact orderedBoundaryPiece_true_normalize i z

/-- Every actual boundary equivalence class has a canonical original native triangle representative.
-/
theorem boundaryPiece_normalize (x : BoundaryPieces) :
    ∃ (b : Bool) (i : Fin 4) (z : Convexity.StdSimplex ℝ (Fin 3)), triangleCanonical b z ∧
      Quotient.mk (Relation.EqvGen.setoid BoundaryFaceIdentification) x =
        Quotient.mk _ (orderedBoundaryPiece b i z) := by
  let z := (tileTriangleHomeomorph x.1 x.2.1).symm x.2.2
  have hx : tileTriangleMap x.1 x.2.1 z = x.2.2 :=
    (tileTriangleHomeomorph x.1 x.2.1).apply_symm_apply x.2.2
  obtain ⟨b, i, y, hy, he⟩ := orderedBoundaryPiece_normalize x.1 x.2.1 z
  refine ⟨b, i, y, hy, ?_⟩
  simpa only [orderedBoundaryPiece, hx, Sigma.eta, Prod.eta] using he

/-- The actual affine map of the eight-triangle quotient to the native torus is injective. -/
theorem boundaryLinkTorusMap_injective : Function.Injective boundaryLinkTorusMap := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      obtain ⟨b, i, z, hz, hx⟩ := boundaryPiece_normalize x
      obtain ⟨c, j, w, hw, hy⟩ := boundaryPiece_normalize y
      have ht : boundaryPiecesTorusMap (orderedBoundaryPiece b i z) =
          boundaryPiecesTorusMap (orderedBoundaryPiece c j w) := by
        change boundaryLinkTorusMap (Quotient.mk _ (orderedBoundaryPiece b i z)) =
          boundaryLinkTorusMap (Quotient.mk _ (orderedBoundaryPiece c j w))
        rw [← hx, ← hy]
        exact h
      obtain ⟨rfl, rfl, rfl⟩ := canonical_torus_injective b c i j z w hz hw ht
      exact hx.trans hy.symm

/-- The eight actual native truncation triangles modulo their prescribed original sides
are homeomorphic to the native torus with periods one and four. -/
def boundaryLinkTorusHomeomorph : BoundaryLink ≃ₜ BoundaryTorus where
  toEquiv := Equiv.ofBijective boundaryLinkTorusMap
    ⟨boundaryLinkTorusMap_injective, boundaryLinkTorusMap_surjective⟩
  continuous_toFun := continuous_boundaryLinkTorusMap
  continuous_invFun := by
    let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
    let : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
    let e := Equiv.ofBijective boundaryLinkTorusMap
      ⟨boundaryLinkTorusMap_injective, boundaryLinkTorusMap_surjective⟩
    have hq : Topology.IsQuotientMap boundaryLinkTorusMap :=
      .of_surjective_continuous boundaryLinkTorusMap_surjective continuous_boundaryLinkTorusMap
    apply hq.continuous_iff.mpr
    change Continuous (fun x => e.symm (e x))
    convert (continuous_id : Continuous (fun x : BoundaryLink => x)) using 1
    funext x
    exact e.symm_apply_apply x

end TauCeti.FigureEight
