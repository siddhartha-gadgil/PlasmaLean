/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMeterLaw
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewTransfer

/-! # One calibrated response for the full rate family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

/-- `d₀` is a single run used to specify the common coefficients. The
near-vacuum energy uses the measured electric field in SI units. Its
leading coefficient has a simultaneous positive lower bound on each
chosen band, independent of the rates and polarization. -/
structure CommonResponse (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (m : ℝ → ℝ) (c₁ c₂ : ℝ) {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}
    (r : Measurement d) : Prop where
  current : CurrentSlope d.evolution.J (current₀ d) (affine d₀ (α 0) (α 2))
  range : coefficient d₀ (α 0) (α 2) ∈
    Icc (c₁*(1+α 0+α 2)^2) (c₂*(1+α 0+α 2)^2)
  quartic : Tendsto (fun t => electricJoules d t / t^4)
    (𝓝[>] 0) (𝓝 (coefficient d₀ (α 0) (α 2)))
  prices : ∀ δ > (0:ℝ), ∀ e : Space, ‖e‖ = 1 →
    m δ ≤ Sensor.price (Sensor.rim v w Λ δ) e (affine d₀ (α 0) (α 2))
  meters : ∀ δ > (0:ℝ), ∀ ε > (0:ℝ),
    let D := Sensor.rim v w Λ δ
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 →
      |Sensor.measuredJoules d D e r t / t^4 - Sensor.price D e (affine d₀ (α 0) (α 2))| < ε
  early : ∀ δ > (0:ℝ),
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 →
      m δ/2*t^4 < Sensor.measuredJoules d (Sensor.rim v w Λ δ) e r t

theorem common_prices (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    ∃ m : ℝ → ℝ, (∀ δ > (0:ℝ), 0 < m δ) ∧ ∃ c₁ > (0:ℝ), ∃ c₂ > (0:ℝ),
      ∀ {β' : Fin 6 → ℝ}, (∀ i, 0 ≤ β' i) →
      ∀ {d : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
        (r' : Measurement d), CommonResponse dc m c₁ c₂ r' := by
  choose! m k j _ using fun (δ : ℝ) (h : 0 < δ) => Sensor.all_rates r p h
  obtain ⟨c₁,s,c₂,t,f⟩ := quadrant_bounds r p
  refine ⟨m,k,c₁,s,c₂,t,?_⟩
  intro β' h d r'
  let B := affine dc (β' 0) (β' 2)
  have a : CurrentSlope d.evolution.J (current₀ d) B := (slope_iff dc r' h).mpr rfl
  have b (δ : ℝ) (q : 0 < δ) (e : Space) (n : ‖e‖ = 1) :
      m δ ≤ Sensor.price (Sensor.rim v w Λ δ) e B :=
    j δ q e n _ (h 0) _ (h 2)
  refine ⟨a,f _ (h 0) _ (h 2),affine_quartic dc r' h,b,?_,?_⟩
  · intro δ _ ε pe D
    filter_upwards [Sensor.uniform_quartic d D a pe,Sensor.early_rim_identity d r' δ]
      with t g o e n
    rw [o e]
    exact g e n
  intro δ q
  filter_upwards [Sensor.uniform_quartic d (Sensor.rim v w Λ δ) a (half_pos (k δ q)),
    Sensor.early_rim_identity d r' δ, self_mem_nhdsWithin] with t g o i e n
  rw [o e]
  apply (lt_div_iff₀ (pow_pos (show 0 < t from i) 4)).mp
  linarith only [b δ q e n,(abs_lt.mp (g e n)).1]

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
