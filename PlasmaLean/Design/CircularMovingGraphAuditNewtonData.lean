/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonModes

/-! # Return map and neighboring degree-one curves on arbitrary strips -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

/-- Total representatives are used for the translation laws. The analytic
conditions below concern only the indicated open neighborhoods. -/
structure Curve (X : ℂ → Angles) (b : ℝ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z
  real : ∀ t : ℝ, RealPair (X t)
  degree : ∀ z, X (z+2*π) = X z + ((2*π,0):Angles)

/-- Sum of uniform errors of the position and tangent. -/
def Near (Y X : ℂ → Angles) (b r : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ r ∧
    ∀ z : ℂ, |z.im| < b → ‖Y z - X z‖ ≤ u ∧ ‖deriv Y z - deriv X z‖ ≤ v

structure Patch (P : Angles → Angles) (ρ : Angles → ℂ) (m : ℝ) (y : Angles) : Prop where
  dp : DifferentiableAt ℂ P y
  ddp : DifferentiableAt ℂ (fderiv ℂ P) y
  dr : DifferentiableAt ℂ ρ y
  nz : ρ y ≠ 0
  real : RealPair y → RealPair (P y) ∧ (ρ y).im = 0
  first : ‖fderiv ℂ P y‖ ≤ m
  second : ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ m
  density : ‖ρ y‖ ≤ m
  reciprocal : ‖(ρ y)⁻¹‖ ≤ m
  change : ‖fderiv ℂ ρ y‖ ≤ m

def twist (P : Angles → Angles) (ρ : Angles → ℂ) (X : ℂ → Angles) (Ω : ℝ) (z : ℂ) :=
  (fderiv ℂ P (X z) (0,1)).1 / (ρ (X z) * (deriv X z).1 * (deriv X (z+Ω)).1)

structure Tube (P : Angles → Angles) (ρ : Angles → ℂ) (X : ℂ → Angles)
    (Ω b σ m : ℝ) (s : ℝ := 1) : Prop where
  patch : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.ball (X z) σ, Patch P ρ m y
  area : ∀ z : ℂ, |z.im| < b → P (X z) ∈ Metric.ball (X (z+Ω)) σ →
    ρ (P (X z)) * (fderiv ℂ P (X z)).det = ρ (X z)
  slope : ∀ z : ℂ, |z.im| < b → 1/m ≤ (deriv X z).1.re
  mean : s/m ≤ ‖avg (twist P ρ X Ω)‖
  meet : ∃ t u : ℝ, P (X t) = X u

structure Data (P : Angles → Angles) (ρ : Angles → ℂ) (X₀ : ℂ → Angles)
    (Ω b₀ σ m : ℝ) (s : ℝ := 1) : Prop where
  ret : ∀ a, P (a+((2*π,0):Angles)) = P a + ((2*π,0):Angles)
  density : Function.Periodic ρ ((2*π,0):Angles)
  tangent : ∀ z : ℂ, |z.im| < b₀ → ‖deriv X₀ z‖ ≤ m
  tube : ∀ X b, 0 < b → b ≤ b₀ → Curve X b → Near X X₀ b (2*σ) → Tube P ρ X Ω b σ m s

/-- The two derivatives which scale with the twist in the shrinking-annulus
problem. The radial bound is needed only at the curve. -/
structure SmallTwist (P : Angles → Angles) (X : ℂ → Angles) (b σ m s : ℝ) : Prop where
  shear : ∀ z : ℂ, |z.im| < b → ‖(fderiv ℂ P (X z) (0,1)).1‖ ≤ s*m
  second : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.ball (X z) σ,
    ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ s*m

theorem unit_twist {P : Angles → Angles} {ρ : Angles → ℂ} {X : ℂ → Angles}
    {b σ m : ℝ} (ps : 0 < σ)
    (a : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.ball (X z) σ, Patch P ρ m y) :
    SmallTwist P X b σ m 1 := by
  constructor
  · intro z hz
    have h := a z hz _ (Metric.mem_ball_self ps)
    refine (norm_fst_le _).trans (((fderiv ℂ P (X z)).le_opNorm _).trans ?_)
    simpa [Prod.norm_def] using h.first
  · intro z hz y hy
    simpa only [one_mul] using (a z hz y hy).second

def recArea (ρ : Angles → ℂ) (y : Angles) := (ρ y)⁻¹

theorem torsion_eq (P : Angles → Angles) (ρ : Angles → ℂ) (X : ℂ → Angles) (Ω : ℝ) :
    torsion P X (recArea ρ) Ω = twist P ρ X Ω := by
  funext z
  rw [torsion,transverse,show ((0,recArea ρ (X z) / (deriv X z).1) : Angles) =
    (recArea ρ (X z) / (deriv X z).1) • ((0,1):Angles) by simp]
  rw [map_smul,Prod.smul_fst,smul_eq_mul]
  unfold twist recArea RotationSeries.jac
  simp only [div_eq_mul_inv,mul_inv]
  ring


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
