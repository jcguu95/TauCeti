/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.CollarProduct
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Original native vertex-cone coordinates

The coordinate carrier is the disjoint union of the four actual open vertex
cones in each original tetrahedron, before passing to the face quotient.
-/

@[expose] public noncomputable section

namespace TauCeti.FigureEight

/-- The eight original native open vertex cones, retaining their actual simplex carrier. -/
abbrev ConePieces := Bool × (Σ i : Fin 4, vertexCone i)

/-- In each original cone, normalize the native transverse coordinates to the actual cutoff face. -/
def coneCutoffHomeomorph (i : Fin 4) : vertexCone i ≃ₜ VertexLevel × truncationFace i :=
  (vertexConeHomeomorph i).symm.trans
    ((Homeomorph.refl VertexLevel).prodCongr (boundaryTriangleHomeomorph i))

/-- Native cone coordinates on the actual disjoint union, with the ideal vertex index retained. -/
def coneSigmaHomeomorph : (Σ i : Fin 4, vertexCone i) ≃ₜ
    Σ i : Fin 4, VertexLevel × truncationFace i where
  toEquiv := Equiv.sigmaCongrRight fun i => (coneCutoffHomeomorph i).toEquiv
  continuous_toFun := continuous_sigma fun i =>
    continuous_sigmaMk.comp (coneCutoffHomeomorph i).continuous_toFun
  continuous_invFun := continuous_sigma fun i =>
    continuous_sigmaMk.comp (coneCutoffHomeomorph i).continuous_invFun

/-- Rearrange the native radial coordinate and the actual indexed cutoff faces continuously. -/
def coneRadialHomeomorph : (Σ i : Fin 4, vertexCone i) ≃ₜ
    VertexLevel × (Σ i : Fin 4, truncationFace i) :=
  coneSigmaHomeomorph.trans ((by
    exact {
      toEquiv := Equiv.sigmaCongrRight fun i =>
        (Homeomorph.prodComm VertexLevel (truncationFace i)).toEquiv
      continuous_toFun := continuous_sigma fun i =>
        continuous_sigmaMk.comp (Homeomorph.prodComm VertexLevel (truncationFace
          i)).continuous_toFun
      continuous_invFun := continuous_sigma fun i =>
        continuous_sigmaMk.comp (Homeomorph.prodComm VertexLevel (truncationFace
          i)).continuous_invFun }
    : (Σ i : Fin 4, VertexLevel × truncationFace i) ≃ₜ
      Σ i : Fin 4, truncationFace i × VertexLevel).trans
    (Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)))

/-- The actual eight original vertex cones have native radial and original boundary-piece
coordinates. -/
def conePiecesHomeomorph : ConePieces ≃ₜ CollarPieces :=
  ((Homeomorph.refl Bool).prodCongr coneRadialHomeomorph).trans
    ((Homeomorph.prodAssoc Bool VertexLevel (Σ i : Fin 4, truncationFace i)).symm.trans
      (((Homeomorph.prodComm Bool VertexLevel).prodCongr
        (Homeomorph.refl (Σ i : Fin 4, truncationFace i))).trans
        (Homeomorph.prodAssoc VertexLevel Bool (Σ i : Fin 4, truncationFace i))))

/-- Native radial coordinates read the original vertex weight. -/
@[simp] theorem conePiecesHomeomorph_level (b : Bool) (i : Fin 4) (x : vertexCone i) :
    (conePiecesHomeomorph (b, ⟨i, x⟩)).1.val = x.val.weights i := rfl

/-- Native transverse coordinates are the actual cutoff face, retaining the original tetrahedron. -/
@[simp] theorem conePiecesHomeomorph_boundary (b : Bool) (i : Fin 4) (x : vertexCone i) :
    (conePiecesHomeomorph (b, ⟨i, x⟩)).2 =
      (b, ⟨i, boundaryTriangleHomeomorph i (vertexConeTriangle i x)⟩) := rfl

end TauCeti.FigureEight
