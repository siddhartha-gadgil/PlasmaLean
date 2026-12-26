/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingModeTags
public import PlasmaLean.Design.CircularMovingRealModes

/-! # Trial matrices and coercivity in real Fourier coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency


theorem real_coercivity (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset FaceMode), (∀ k ∈ S, -k ∈ S) →
      ∀ (z : TwoFaces S → ℝ) (h k : Label) (v : ShapeDerivative i o h k),
      h = realPoly S (onFace z false) → k = realPoly S (onFace z true) →
      (∑ j, R (tag S j) 0 * z j ^ 2) ≤ C * totalEnergy v v := by
  obtain ⟨C,pC,hC⟩ := polynomial_coercivity i o oi oo axis ci co nest
  refine ⟨C,pC,?_⟩
  intro S sym z h k v eh ek
  subst h k
  have t := hC S S _ _ _ _ v (realPoly_eq sym _) (realPoly_eq sym _)
  rw [real_modeMass sym,real_modeMass sym] at t
  simp only [tag,fold_zero]
  exact (sum_faces z (fun q x => R q 0 * x ^ 2)).le.trans t

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ι : Type*} [Fintype ι] [DecidableEq ι]

def trialMatrix (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (build : (ι → ℝ) →ₗ[ℝ] X) (i j : ι) :=
  A (build (Pi.single i 1)) (build (Pi.single j 1))

theorem trialMatrix_pair (A : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (build : (ι → ℝ) →ₗ[ℝ] X)
    (z w : ι → ℝ) :
    A (build z) (build w) = modePair (trialMatrix A build) z w := by
  have decomp (x : ι → ℝ) : build x = ∑ i, x i • build (Pi.single i 1) := by
    rw [← show build (∑ i, x i • Pi.single i (1:ℝ)) = ∑ i, x i • build (Pi.single i 1)
      from by simp]
    congr 1
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [decomp z,decomp w,map_sum A,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [trialMatrix,mul_comm,mul_left_comm]

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
