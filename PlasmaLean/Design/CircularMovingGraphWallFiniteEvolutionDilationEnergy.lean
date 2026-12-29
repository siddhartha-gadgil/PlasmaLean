/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDilationKinematics

/-! # Virtual work, kinetic energy and power under dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

variable {a : ℝ}

private theorem inertia (ha : a ≠ 0) (μ ρ d w : ℝ) :
    μ*(ρ/a^2)*d*(a^2*w) = μ*ρ*d*w := by field_simp

/-- Pressure and magnetic stresses are simply pulled back in time. The
inertial stress is unchanged when the reference mass density is divided
by the square of the time factor. -/
theorem spatialWork_dilate (ha : a ≠ 0) (B : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) (X : Space → Space) :
    spatialWork B (dilate a R) μ p (ρ/a^2) γ t X =
      spatialWork B R μ p ρ γ (a*t) X := by
  funext y
  rw [spatialWork,spatialWork,spatialAcceleration_dilate,Pi.smul_apply,
    real_inner_smul_right,inertia ha]
  rfl

theorem kineticAt_dilate (ha : a ≠ 0) (R : ℝ → Space ≃ₜ Space) (μ ρ t : ℝ) (x : Space) :
    μ*(ρ/a^2)*‖Material.velocity (dilate a R) t x‖^2 =
      μ*ρ*‖Material.velocity R (a*t) x‖^2 := by
  rw [velocity_dilate,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

theorem kinetic_dilate (ha : a ≠ 0) (D : Set Space) (R : ℝ → Space ≃ₜ Space) (μ ρ t : ℝ) :
    kinetic D (dilate a R) μ (ρ/a^2) t = kinetic D R μ ρ (a*t) := by
  simp only [kinetic,kineticAt_dilate ha]

theorem energyAt_dilate (ha : a ≠ 0) (B : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) (x : Space) :
    energyAt B (dilate a R) μ p (ρ/a^2) γ t x = energyAt B R μ p ρ γ (a*t) x := by
  rw [energyAt,kineticAt_dilate ha]
  rfl

theorem motionEnergy_dilate (ha : a ≠ 0) (v : TraceVacuum l j A M G F)
    (μ ρ σ : ℝ) (m : Paths) (t : ℝ) :
    motionEnergy v μ (ρ/a^2) (σ/a^2) (m.dilate a) t =
      motionEnergy v μ ρ σ m (a*t) := by
  simp only [motionEnergy,Paths.dilate,kinetic_dilate ha]

theorem totalEnergy_dilate (ha : a ≠ 0) (v : TraceVacuum l j A M G F) (H : Space → Space)
    (W : Set Space) (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) :
    totalEnergy v H W μ p q (ρ/a^2) (σ/a^2) γ (m.dilate a) t =
      totalEnergy v H W μ p q ρ σ γ m (a*t) := by
  simp only [totalEnergy,Paths.dilate,kinetic_dilate ha,dilate]

theorem powerAt_dilate (ha : a ≠ 0) (B : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) (x : Space) :
    powerAt B (dilate a R) μ p (ρ/a^2) γ t x =
      a * powerAt B R μ p ρ γ (a*t) x := by
  have idF : Material.F (dilate a R) t = Material.F R (a*t) := rfl
  have idJ : Material.J (dilate a R) t = Material.J R (a*t) := rfl
  simp only [powerAt,Fdot_dilate,Jdot_dilate,velocity_dilate,acceleration_dilate,
    show (a • Fdot R (a*t) x) (B x) = a • Fdot R (a*t) x (B x) from rfl,
    Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    idF,idJ]
  rw [show μ*(ρ/a^2)*(a^2*(a*⟪Material.velocity R (a*t) x,acceleration R (a*t) x⟫)) =
    a*(μ*ρ*⟪Material.velocity R (a*t) x,acceleration R (a*t) x⟫) by field_simp]
  ring

theorem power_dilate (ha : a ≠ 0) (D : Set Space) (B : Space → Space)
    (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) :
    power D B (dilate a R) μ p (ρ/a^2) γ t = a * power D B R μ p ρ γ (a*t) := by
  simp only [power,powerAt_dilate ha,integral_const_mul]

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
