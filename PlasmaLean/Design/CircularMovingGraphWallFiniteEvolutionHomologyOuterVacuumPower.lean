/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterWorkHistory

/-! # Arbitrary moving sheets and the pressure derivative of the minimum vacuum energy -/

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

namespace Outer

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


include u

/-- The true gap chart is needed only on the time interval of the
solution. Tangential slip is unrestricted and the shape is arbitrary. -/
theorem vacuum_power (w : Solution v H W μ p q ρ σ γ m I) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) :
    HasDerivWithinAt
      (fun t => Gap.minimum (W \ core v.S v.w) (H+v.correction.Y) (m.gap t))
      (2 * movedFlux Ψ o (fluxPull (m.gap t)
        ((-pressure v.G m.shell (μ*q) γ t) • spatialVelocity m.gap t))) I t := by
  obtain ⟨Y,b,g⟩ := w.equations t ht
  have a := w.motion
  have c : ContDiff ℝ 1 (Material.velocity m.gap t) :=
    (smooth_velocity a.gap).comp (contDiff_const.prodMk contDiff_id)
  have k : ContDiff ℝ 1 (spatialVelocity m.gap t) :=
    c.comp ((a.chart _ ht).backward.of_le (by norm_num))
  have l := (MotionOn.velocity_test u a ht d).wall
  have e := pressure_transport (R:=m.gap) u a ht g k l a.gap
    (fun x _ => Gap.positive (a.chart t ht) x) rfl
  rw [← e]
  exact b.rate_spatial (outer_side u) a.chart a.gap ht

theorem test_pressure (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (c : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ) :
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (fluxPull (m.gap t) ((-pressure v.G m.shell (μ*q) γ t) • Z)) :=
  pressure_transport u a ht w c f a.gap (fun x _ => Gap.positive (a.chart t ht) x) rfl

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
