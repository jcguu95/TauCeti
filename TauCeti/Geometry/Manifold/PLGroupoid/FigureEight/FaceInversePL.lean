/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.FigureEight.FacePlaneRegion
public import TauCeti.Topology.PL.Product

/-!
# PL recovery of the original native face-seam weights

The actual inverse weights are a continuous affine map of the absolute normal
coordinate and the two unchanged tangential coordinates. The original signed
normal has two linear pieces. This proves PL recovery of the real original
weights, rather than attributing PL to a transported topological structure.
-/

@[expose] public noncomputable section

open Set

namespace TauCeti.FigureEight

/-- The linear part of native weight recovery from an unsigned face-normal coordinate. -/
def faceUnsignedRecovery : (ℝ × (Fin 2 → ℝ)) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)),
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)),
    -ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) -
      (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)) -
      (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)),
    ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)]

/-- The genuine continuous affine unsigned-weight recovery, retaining native total one. -/
def faceRecoveryAffine : (ℝ × (Fin 2 → ℝ)) →ᴬ[ℝ] (Fin 4 → ℝ) :=
  faceUnsignedRecovery.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ ![0, 0, 1, 0]

/-- Native affine unsigned recovery is precisely the original four vertex-weight formula. -/
theorem faceRecoveryAffine_apply (q : ℝ × (Fin 2 → ℝ)) :
    faceRecoveryAffine q = ![q.2 0, q.2 1, 1 - q.1 - q.2 0 - q.2 1, q.1] := by
  funext k
  fin_cases k <;> simp [faceRecoveryAffine, faceUnsignedRecovery]
  ring

/-- The actual recovered native face-seam weights are PL on every coordinate subset. -/
theorem isPLOn_faceTubeRecoveredWeights (s : Set (ℝ × (Fin 2 → ℝ))) :
    TauCeti.IsPLOn faceTubeRecoveredWeights s := by
  have hn : TauCeti.IsPLOn (fun q : ℝ × (Fin 2 → ℝ) => |q.1|) s :=
    (TauCeti.isPLOn_abs univ).comp
      (TauCeti.isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ ℝ (Fin 2 →
        ℝ)).toContinuousAffineMap s)
      (mapsTo_univ _ _)
  have ht : TauCeti.IsPLOn (fun q : ℝ × (Fin 2 → ℝ) => q.2) s :=
    TauCeti.isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ ℝ (Fin 2 →
      ℝ)).toContinuousAffineMap s
  refine ((TauCeti.isPLOn_continuousAffineMap faceRecoveryAffine univ).comp (hn.prodMk ht)
    (mapsTo_univ _ _)).congr ?_
  intro q _
  exact (faceRecoveryAffine_apply (|q.1|, q.2)).symm

end TauCeti.FigureEight
