/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointDirect

/-! # Material deformation, kinetic energy and virtual work -/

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

namespace Material

/-- Spatial deformation gradient of the material motion. -/
def F (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  fderiv ℝ (R t) x

def J (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) := (F R t x).det

def Fdot (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  deriv (fun s => F R s x) t

def Jdot (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  deriv (fun s => J R s x) t

def velocity (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  deriv (fun s => R s x) t

def acceleration (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  deriv (fun s => velocity R s x) t

/-- Kinetic energy in magnetic units for constant reference mass density ρ. -/
def kinetic (D : Set Space) (R : ℝ → Space ≃ₜ Space) (μ ρ t : ℝ) :=
  ∫ x in D, μ*ρ*‖velocity R t x‖^2

/-- Local material virtual work, half the rate in magnetic units. -/
def powerAt (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) (x : Space) :=
  ⟪F R t x (B x),Fdot R t x (B x)⟫ / J R t x -
  ‖F R t x (B x)‖^2 * Jdot R t x / (2 * J R t x ^ 2) -
  μ*p*(J R t x)^(-γ)*Jdot R t x +
  μ*ρ*⟪velocity R t x,acceleration R t x⟫

def power (D : Set Space) (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) := ∫ x in D, powerAt B R μ p ρ γ t x

/-- Magnetic and adiabatic energy per unit reference volume. -/
def potentialAt (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p γ t : ℝ) (x : Space) :=
  ‖F R t x (B x)‖^2 / J R t x + 2*(μ*p)/(γ-1) * (J R t x)^(1-γ)

/-- Total plasma energy per unit reference volume. -/
def energyAt (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ) (x : Space) :=
  potentialAt B R μ p γ t x + μ*ρ*‖velocity R t x‖^2

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
