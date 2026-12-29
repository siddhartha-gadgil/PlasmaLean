/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniformEdges

/-! # Uniform initial energy for the translation parameter -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

variable {L C : ℝ} {Z : Space → ℝ → Profile MHD.Index}

theorem scale_D (w : List (Fin 3)) (a : ℝ) (f : Space → ℝ) :
    Hyperbolic.D w (a • f) = a • Hyperbolic.D w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    rw [Hyperbolic.D,ih,fderiv_const_smul_field]
    rfl

theorem dens_zero (χ φ : Space → ℝ) (c : Space) (B : Space → Space) (x : Space) :
    data χ φ c B x MHD.den = 0 := by
  change χ x * (1-1) = 0
  ring

theorem vel_metric (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (c : Space) (B : Space → Space)
    (x : Space) (i : Fin 3) :
    MHD.metric μ p ρ γ (MHD.vel i) (data χ φ c B x) = μ * ρ := by
  change μ * ρ * MHD.clip _ = _
  simp [MHD.clip,dens_zero]

def launchFactor (χ φ : Space → ℝ) (x : Space) := χ x * smoothTransition (3*φ x - 1)

theorem vel_initial (χ φ : Space → ℝ) (c : Space) (B : Space → Space) (i : Fin 3) :
    (fun y => data χ φ c B y (MHD.vel i)) = c i • launchFactor χ φ := by
  funext y
  change χ y * ((smoothTransition (3*φ y-1) • c) i) = c i * launchFactor χ φ y
  rw [PiLp.smul_apply,smul_eq_mul,launchFactor]
  ring

/-- The launch energy is a quadratic function of c. Its magnetic
part is independent of c and may be arbitrarily large. -/
theorem energy_formula (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (c : Space) (B : Space → Space) :
    Hyperbolic.energy (MHD.metric μ p ρ γ) (data χ φ c B) =
      (∑ w ∈ words 8, ∑ i, μ * ρ * (c i)^2 * ∫ x, Hyperbolic.D w (launchFactor χ φ) x ^ 2) +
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
    simp only [vel_metric,vel_initial,scale_D,Pi.smul_apply,smul_eq_mul,mul_pow,
      integral_const_mul,mul_assoc]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae
    (Eventually.of_forall fun x => one_mul _)

theorem energy_continuous (μ p ρ γ : ℝ) (χ φ : Space → ℝ) (B : Space → Space) :
    Continuous (fun c : Space => Hyperbolic.energy (MHD.metric μ p ρ γ) (data χ φ c B)) := by
  simp only [energy_formula]
  refine Continuous.add (continuous_finsetSum _ fun w _ => continuous_finsetSum _ ?_)
    continuous_const
  intro i _
  exact (continuous_const.mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.pow 2)).mul
    continuous_const

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
