/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorControl

/-! # Fixed physical readouts on arbitrary metered solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Stability.Peak MeteredRun Flights GraphMetric.Dilation
variable {κ : ℝ≥0} {ρ A : ℝ}


open Pulse.Aperture


/-- All the large- and physical-window global balances and actual
readouts hold on this one meter, regardless of its original sensor. -/
def PhysicalReadout (m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle w.W C Λ tol)
    (B : ℝ) (d : 0 ≤ par.A+10*N) :=
  ∀ D ≥ physical (chargeUnit ε) P₀ Q B, ∀ hd : Collision.A+7000 ≤ D,
    let z := Sensors.radial _ d D hd
    let e := chargeUnit ε
    let g := m.run.g
    let a := m.run.run 0
    (∀ t ∈ Icc 0 10, ∀ᵐ x, Exact z w.a.p par (m.cells t x)) ∧
    GlobalDynamics z w.a.p par masses (charges e) angle 10 L (Λ*R₀+10)
      g a.w a.u₀ (w.H ∘ Dilation.back Λ) m.run.J ∧
    GlobalEnergy z w.a.p par 10 L g a.w a.u₀ m.run.J

theorem RateReadings.exact {α : Fin 6 → ℝ} {width η γ B : ℝ}
    {m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s (fun i v => α i/v^3) w.W C Λ tol}
    (h : RateReadings m width η γ B) (d : 0 ≤ par.A+10*N) : PhysicalReadout m B d := by
  let F := max L (Collision.A+7000)
  have hi : Collision.A+7000 ≤ F := le_max_right _ _
  have fl : L ≤ F := le_max_left _ _
  have big := Aperture.recover (d:=d) (hi:=hi) m.traces m.run.law m.run.whole fl
  intro D wide hd
  exact ⟨read_all m.traces h.2.1 wide,Aperture.dynamics m.traces h.2.1 wide big fl,
    Aperture.balance m.traces h.2.1 wide m.run.raw (by norm_num)⟩

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
