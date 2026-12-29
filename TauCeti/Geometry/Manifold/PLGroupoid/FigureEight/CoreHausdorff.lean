/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.OriginalHausdorff
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CoreOpen
public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.EndRadius

/-!
# Hausdorff topology of the actual compact core

The native truncated-piece quotient embeds in the same original prescribed-face
quotient. Original paths between truncated points remain in the same truncated
pieces, so the actual compact core inherits its Hausdorff topology.
-/

@[expose] public noncomputable section

open Topology Set

namespace TauCeti.FigureEight

/-- Original face equivalence preserves the same native compact truncation cutoff. -/
theorem originalEqvGen_mem_truncated {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    x.2 ∈ truncatedTetrahedron ↔ y.2 ∈ truncatedTetrahedron := by
  have hm := originalEqvGen_maxWeight h
  have he (z : Convexity.StdSimplex ℝ (Fin 4)) : z ∈ truncatedTetrahedron ↔ maxWeight z ≤ 3 / 4 :=
    by
    simp only [truncatedTetrahedron, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · exact maxWeight_le z (3 / 4)
    · intro hz i
      exact (weight_le_maxWeight z i).trans hz
  rw [he x.2, he y.2, hm]

/-- An actual original truncated point as the same native compact-core representative. -/
def truncatedRepresentative (x : OriginalPieces) (hx : x.2 ∈ truncatedTetrahedron) : Pieces :=
  (x.1, ⟨x.2, hx⟩)

/-- Original face paths between actual truncated representatives remain exactly core face paths. -/
theorem originalEqvGen_restrict_truncated {x y : OriginalPieces}
    (h : Relation.EqvGen OriginalFaceIdentification x y) :
    ∀ (hx : x.2 ∈ truncatedTetrahedron) (hy : y.2 ∈ truncatedTetrahedron),
      Relation.EqvGen FaceIdentification (truncatedRepresentative x hx)
        (truncatedRepresentative y hy) := by
  induction h with
  | rel _ _ h =>
    intro hx hy
    exact Relation.EqvGen.rel _ _ (originalFaceIdentification_truncated h hx hy)
  | refl _ =>
    intro hx _
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    intro hx hy
    exact (ih hy hx).symm
  | trans _ _ _ hxy _ ihxy ihyz =>
    intro hx hz
    have hy := (originalEqvGen_mem_truncated hxy).mp hx
    exact Relation.EqvGen.trans _ _ _ (ihxy hx hy) (ihyz hy hz)

/-- The actual compact core includes in the same original untruncated prescribed-face quotient. -/
def coreOriginalInclusion : CompactCore → OriginalQuotient :=
  Quotient.lift (fun x => Quotient.mk (Relation.EqvGen.setoid OriginalFaceIdentification) (x.1,
    x.2.val))
    (fun _ _ h => Quotient.sound (eqvGen_faceIdentification_original h))

/-- The same original inclusion is continuous on the actual compact quotient. -/
theorem continuous_coreOriginalInclusion : Continuous coreOriginalInclusion :=
  (continuous_quot_mk.comp (continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd))).quotient_lift _

/-- No extra point identifications arise by inclusion of the actual compact core in the original
quotient. -/
theorem coreOriginalInclusion_injective : Function.Injective coreOriginalInclusion := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
      intro h
      exact Quotient.sound (originalEqvGen_restrict_truncated (Quotient.exact h)
        x.2.property y.2.property)

/-- The actual native compact core is a closed embedded subspace of the same original quotient. -/
theorem isClosedEmbedding_coreOriginalInclusion : IsClosedEmbedding coreOriginalInclusion :=
  continuous_coreOriginalInclusion.isClosedEmbedding coreOriginalInclusion_injective

/-- The actual compact core is Hausdorff in its original native prescribed-face quotient topology.
-/
instance : T2Space CompactCore := isClosedEmbedding_coreOriginalInclusion.toIsEmbedding.t2Space

end TauCeti.FigureEight
