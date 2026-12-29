/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDAdvect

/-! # The density, induction and momentum blocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

def trace (d : Jet) := ∑ i, column d i (vel i)

variable (μ p γ : ℝ) (z : State) (d : Jet)

theorem density_row :
    contract μ p γ z d den = -(acoustic μ p γ z * clip z) * trace d := by
  rw [contract,trace,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Fintype.sum_sum_type,den,crossTerm,sound,ite_mul,vel]

theorem induction_row (j : Fin 3) :
    contract μ p γ z d (mag j) =
      d (0,flux z) (vel j) - trace d * z (mag j) := by
  rw [contract,trace,Finset.sum_mul,← evaluate_space,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Fintype.sum_sum_type,mag,crossTerm,magnetic,sub_mul,ite_mul,
    Finset.sum_sub_distrib,vel,flux,mul_comm]

theorem momentum_row (i : Fin 3) :
    contract μ p γ z d (vel i) =
      d (0,flux z) (mag i) - (∑ j, z (mag j) * column d i (mag j)) -
        acoustic μ p γ z * clip z * column d i den := by
  have h (a) :
      (∑ j, crossTerm μ p γ a (vel i) j z * column d a j) =
        flux z a * column d a (mag i) -
          (if a = i then ∑ j, z (mag j) * column d i (mag j) else 0) -
          (if a = i then acoustic μ p γ z * clip z * column d i den else 0) := by
    by_cases e : a = i
    · subst a
      simp [Fintype.sum_sum_type,mag,crossTerm,magnetic,sub_mul,ite_mul,
        Finset.sum_sub_distrib,vel,flux,sound,den]
      ring
    simp [Fintype.sum_sum_type,mag,crossTerm,magnetic,ite_mul,
      vel,flux,sound,e]
  rw [contract,← evaluate_space]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
