/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakApertureRecord

/-! # Simultaneous physical sensors on one common sequence of surviving pulses -/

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

open PhaseData

variable {F width η γ B : ℝ} {hi : Collision.A+7000 ≤ F}
    {α : Fin 6 → ℝ} {d : 0 ≤ par.A+10*N}
    {m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d F hi)
      (fun i v => α i/v^3) w.W C Λ tol}
    {S S' : Set Space} {lo hi' l u θ E₀ B₀ Z F₀ : ℝ}
    {plan : PulsePlan X Y (core w.v.R w.v.z) (core w.v.S w.v.w) w.W S lo hi' C Λ}

/-- Choose the surviving tail once, before the physical aperture. The
representatives, fields, entire SI system and every smoothed history are
then shared by all larger apertures. The new extraction is the identity
and every retained regularization reaches the full pulse. -/
theorem RateReadings.reindex (h : RateReadings m width η γ B) (pre : Preset X Y par P₀ N Q)
    (fl : L ≤ F) (hw : ∀ n, (m.run.run n).w = (m.run.run 0).w)
    (mark : w.Marked plan E₀ B₀ Z F₀ m) (log : Stability.SurveyLog m S' l u θ w.sharp) :
    ∃ J : ℕ, ∀ D ≥ physical (chargeUnit ε) P₀ Q B, ∀ hd : Collision.A+7000 ≤ D,
    ∃ z : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L (Sensors.radial _ d D hd)
      (fun i v => α i/v^3) w.W C Λ tol,
      RateReadings z width η γ B ∧ w.Marked plan E₀ B₀ Z F₀ z ∧
      Stability.SurveyLog z S' l u θ w.sharp ∧
      z.cells = m.cells ∧ z.system = m.system ∧ z.run.g = m.run.g ∧ z.run.J = m.run.J ∧
      z.run.z = id ∧ (z.run.run 0).w = (m.run.run 0).w ∧
      (z.run.run 0).u₀ = (m.run.run 0).u₀ ∧
      ∀ n, let i := m.run.z (n+J)
        let v := z.run.run n
        let r := m.run.run i
        z.run.ε n = m.run.ε i ∧ z.run.k n = m.run.k i ∧ (∀ j, z.run.Y j n = m.run.Y j i) ∧
        v.time = 10 ∧ v.time = r.time ∧ v.w = r.w ∧ v.base = r.base ∧ v.u₀ = r.u₀ ∧
        v.D = r.D ∧ v.u = r.u ∧ v.f = r.f := by
  obtain ⟨J,q⟩ := h.1.tail
  refine ⟨J,?_⟩
  intro D wide hd
  obtain ⟨src⟩ := pre.sources (chargeUnit ε) D hd d
  have supp : Aperture.Supported 10 (physical (chargeUnit ε) P₀ Q B) m.cells := h.2.1
  have init := Apertures.initial q src fl wide hw supp
  exact ⟨Apertures.meter q src fl wide hw supp,
    Apertures.current q src fl wide hw supp h,Apertures.marked q src fl wide hw supp mark,
    Apertures.log q src fl wide hw supp log,rfl,rfl,rfl,rfl,rfl,init.1,init.2,
    fun n => ⟨rfl,rfl,fun _ => rfl,q.full n,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
