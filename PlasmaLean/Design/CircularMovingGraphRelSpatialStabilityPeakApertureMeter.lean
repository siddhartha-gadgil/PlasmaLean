/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureRun

/-! # The same fixed sensor on a metered pulse and its approximating histories -/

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

/-- The physical momentum radius suffices for all measurements and
global balances. The same aperture works on a whole tail of the very
regularizations producing this meter. It need not cover the stop radius. -/
theorem RateReadings.aperture {F D width η γ B : ℝ} {hi : Collision.A+7000 ≤ F}
    {α : Fin 6 → ℝ} {d : 0 ≤ par.A+10*N}
    {m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d F hi)
      (fun i v => α i/v^3) w.W C Λ tol}
    (read : RateReadings m width η γ B) (pre : Preset X Y par P₀ N Q)
    (fl : L ≤ F) (hd : Collision.A+7000 ≤ D)
    (wide : physical (chargeUnit ε) P₀ Q B ≤ D) :
    let s := Sensors.radial _ d D hd
    let e := chargeUnit ε
    let g := m.run.g
    let a := m.run.run 0
    let rate := fun i v => α i/v^3
    (∀ t ∈ Icc 0 10, ∀ᵐ x, Exact s w.a.p par (m.cells t x)) ∧
    GlobalDynamics s w.a.p par masses (charges e) rate 10 L (Λ*R₀+10)
      g a.w a.u₀ (w.H ∘ Dilation.back Λ) m.run.J ∧
    GlobalEnergy s w.a.p par 10 L g a.w a.u₀ m.run.J ∧
    ∀ᶠ n in atTop, let i := m.run.z n
      ∃ v : StoppedRun w.v w.H X Y e 10 (by norm_num) par P₀ R₀ N Q L s Λ
        (m.run.k i) m.run.meas (m.run.ε i) tol,
        v.w = (m.run.run i).w ∧ v.u₀ = (m.run.run i).u₀ ∧ v.D = (m.run.run i).D ∧
        v.u = (m.run.run i).u ∧ v.f = (m.run.run i).f ∧ v.time = 10 := by
  refine ⟨read_all m.traces read.2.1 wide,dynamics m.traces read.2.1 wide m.run.law fl,
    Aperture.balance m.traces read.2.1 wide m.run.raw (by norm_num),?_⟩
  obtain ⟨s⟩ := pre.sources (chargeUnit ε) D hd d
  filter_upwards [read.1.late,m.run.sample.mono.tendsto_atTop.eventually m.run.full] with n p e
  exact ⟨(m.run.run (m.run.z n)).withAperture s fl le_rfl e wide p,rfl,rfl,rfl,rfl,rfl,e⟩

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
