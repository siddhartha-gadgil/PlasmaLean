/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStationRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedJoint

/-! # Same-profile surveys with both sharp detector intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}


variable {Lₘ Hₘ : ℝ}

variable {δ : ℝ}

variable (a : Station b y W S w Λ L hi K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ δ)

open Onset.Exposure Onset.Exposure.Helium

theorem Station.windows (p : 0 < ε) {γ J₀ : ℝ} (q : 0 < γ) (t : 0 ≤ J₀)
    (U : Set Space) (k : ∀ e : Space, ‖e‖ = 1 → ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950 * n) • Onset.Sensor.probe U e (packetWave a.d₀ (-(n:ℝ)))) atTop (𝓝 0)) :
    ∃ b' > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ J₀ → α 2 ≤ J₀ →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a.d₀.profile ∧ ∃ r : Measurement d,
      Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
      Onset.CommonResponse a.d₀ a.m a.c₁ a.c₂ r ∧
      Windows a.d₀ r γ δ U η c b' := by
  obtain ⟨b',j,g⟩ := simultaneous (α:=fun _ => 0) a.polarized a.r₀ (fun _ => le_rfl)
    p a.overlap a.off q t U k

  refine ⟨b',j,?_⟩
  filter_upwards [g] with η u
  obtain ⟨c,j,h⟩ := u.2
  refine ⟨u.1,c,j,?_⟩
  intro α n l m
  obtain ⟨d,e,r,i,f,_⟩ := a.all α n
  exact ⟨d,e,r,i,f,h α n l m d r⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
