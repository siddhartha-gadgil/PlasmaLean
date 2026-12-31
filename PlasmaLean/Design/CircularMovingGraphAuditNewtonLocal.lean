/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonData

/-! # Degree-one lifts specified only on their strips -/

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
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d : ℝ}

structure StripCurve (X : ℂ → Angles) (b : ℝ) : Prop where
  hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ X z
  real : ∀ t : ℝ, RealPair (X t)
  degree : ∀ z : ℂ, |z.im| < b → X (z+2*π) = X z + ((2*π,0):Angles)

theorem Curve.strip (x : Curve X b) : StripCurve X b :=
  ⟨x.hol,x.real,fun z _ => x.degree z⟩

theorem StripCurve.extend (x : StripCurve X b) (pb : 0 < b) :
    ∃ Z : ℂ → Angles, Curve Z b ∧ ∀ z : ℂ, |z.im| < b →
      Z z = X z ∧ deriv Z z = deriv X z := by
  let Z := fun z : ℂ => if |z.im| < b then X z else ((z,0):Angles)
  have same (z : ℂ) (hz : |z.im| < b) : Z =ᶠ[𝓝 z] X := by
    filter_upwards [(isOpen_lt (Complex.continuous_im.abs) (continuous_const (y := b))).eventually_mem hz]
      with y hy
    exact ite_eq_left hy
  refine ⟨Z,⟨fun z hz => (x.hol z hz).congr_of_eventuallyEq (same z hz),
    fun t => by rw [(same _ (by simpa)).eq_of_nhds]; exact x.real t,?_⟩,
    fun z hz => ⟨(same z hz).eq_of_nhds,(same z hz).deriv_eq⟩⟩
  intro z
  by_cases hz : |z.im| < b
  · simpa [Z,hz] using x.degree z hz
  · simp [Z,hz]

structure Annulus (V : Set Angles) (P : Angles → Angles) (ρ : Angles → ℂ) : Prop where
  op : IsOpen V
  periodic : ∀ y : Angles, y + ((2*π,0):Angles) ∈ V ↔ y ∈ V
  lift : ∀ y ∈ V, P (y + ((2*π,0):Angles)) = P y + ((2*π,0):Angles)
  density : ∀ y ∈ V, ρ (y + ((2*π,0):Angles)) = ρ y
  area : ∀ y ∈ V, P y ∈ V → ρ (P y) * (fderiv ℂ P y).det = ρ y

structure Uniform (V : Set Angles) (P : Angles → Angles) (ρ : Angles → ℂ)
    (X₀ : ℂ → Angles) (Ω b₀ σ m : ℝ) (s : ℝ := 1) : Prop where
  tangent : ∀ z : ℂ, |z.im| < b₀ → ‖deriv X₀ z‖ ≤ m
  bound : ∀ X b, 0 < b → b ≤ b₀ → StripCurve X b → Near X X₀ b (2*σ) →
    (∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.ball (X z) σ, y ∈ V ∧ Patch P ρ m y) ∧
    (∀ z : ℂ, |z.im| < b → 1/m ≤ (deriv X z).1.re) ∧
    s/m ≤ ‖avg (twist P ρ X Ω)‖ ∧ ∃ t u : ℝ, P (X t) = X u

/-- Uniform hypotheses in the small-twist regime, including a lower
bound `s/m` for the absolute mean shear. -/
structure Scaled (V : Set Angles) (P : Angles → Angles) (ρ : Angles → ℂ)
    (X₀ : ℂ → Angles) (Ω b₀ σ m s : ℝ) : Prop extends Uniform V P ρ X₀ Ω b₀ σ m s where
  small : ∀ X b, 0 < b → b ≤ b₀ → StripCurve X b → Near X X₀ b σ →
    SmallTwist P X b σ m s

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
