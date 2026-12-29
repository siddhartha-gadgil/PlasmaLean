/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyRecover

/-! # The homologous launch energy depends quadratically on its rate -/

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

namespace Homology

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

theorem dens_zero (χ φ : Space → ℝ) (c : ℝ) (B : Space → Space) (x : Space) :
    data χ φ c B x MHD.den = 0 := by
  change χ x * (1-1) = 0
  ring

theorem vel_metric (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (c : ℝ) (B : Space → Space)
    (x : Space) (i : Fin 3) :
    MHD.metric μ p ρ γ (MHD.vel i) (data χ φ c B x) = μ * ρ := by
  change μ * ρ * MHD.clip _ = _
  simp [MHD.clip,dens_zero]

def launchFactor (χ φ : Space → ℝ) (i : Fin 3) (x : Space) :=
  χ x * smoothTransition (3*φ x - 1) * x i

theorem vel_initial (χ φ : Space → ℝ) (c : ℝ) (B : Space → Space) (i : Fin 3) :
    (fun y => data χ φ c B y (MHD.vel i)) = c • launchFactor χ φ i := by
  funext y
  change χ y * ((smoothTransition (3*φ y-1) • (c • y)) i) = c * launchFactor χ φ i y
  rw [PiLp.smul_apply,smul_eq_mul,PiLp.smul_apply,smul_eq_mul,launchFactor]
  ring

/-- The launch energy is a quadratic function of c. Its magnetic
part is independent of c and may be arbitrarily large. -/
theorem energy_formula (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (c : ℝ) (B : Space → Space) :
    Hyperbolic.energy (MHD.metric μ p ρ γ) (data χ φ c B) =
      (∑ w ∈ words 8, ∑ i, μ * ρ * c^2 * ∫ x, Hyperbolic.D w (launchFactor χ φ i) x ^ 2) +
        MHD.h8Sq (χ • B) := by
  rw [Hyperbolic.energy,MHD.h8Sq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type]
  have j : (Sum.inl default : MHD.Index) = MHD.den := rfl
  simp only [j,dens_zero,MHD.zero_derivative,zero_pow (by decide : 2 ≠ 0),
    mul_zero,integral_zero,zero_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change (∫ x, MHD.metric μ p ρ γ (MHD.vel i) (data χ φ c B x) *
      Hyperbolic.D w (fun y => data χ φ c B y (MHD.vel i)) x ^ 2) = _
    simp only [vel_metric,vel_initial,Drift.scale_D,Pi.smul_apply,smul_eq_mul,mul_pow,
      integral_const_mul,mul_assoc]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae
    (Eventually.of_forall fun x => one_mul _)

theorem energy_continuous (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (B : Space → Space) :
    Continuous (fun c : ℝ => Hyperbolic.energy (MHD.metric μ p ρ γ) (data χ φ c B)) := by
  simp only [energy_formula]
  refine Continuous.add (continuous_finsetSum _ fun w _ => continuous_finsetSum _ ?_)
    continuous_const
  intro i _
  exact (continuous_const.mul (continuous_id.pow 2)).mul continuous_const

theorem data_continuous (χ φ : Space → ℝ) (B : Space → Space) :
    Continuous (fun c => data χ φ c B) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  rintro (_|i|i)
  · change Continuous (fun _ : ℝ => χ y * (1-1))
    exact continuous_const
  · change Continuous (fun c : ℝ => data χ φ c B y (MHD.vel i))
    have j (c : ℝ) : data χ φ c B y (MHD.vel i) = c * launchFactor χ φ i y :=
      congrFun (vel_initial χ φ c B i) y
    simp only [j]
    exact continuous_id.mul continuous_const
  change Continuous (fun _ : ℝ => χ y * B y i)
  exact continuous_const

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
