/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorMeter

/-! # One launch tolerance and one scale threshold suffice for every uncut instrument -/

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


/-- Control every metered solution at a single tolerance and scale,
uniformly over sensors. The class retains the uncut equation and actual
energy balance, as required in the definition of a metered run. -/
def IntrinsicControl (w : Device τ β) (X : Rel.Kernel.Zone w.a c 1) (Y : Rel.Kernel.Zone w.a c 0.9)
    (ε width η γ : ℝ) (par : Parameters) (P₀ R₀ N Q L : ℝ) (α : Fin 6 → ℝ) (B : ℝ) :=
  ∃ δ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) δ, ∀ {C : ℝ} {s : Sensors}
    (m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s (fun i v => α i/v^3) w.W C Λ amp),
    RateReadings m width η γ B

variable {F width η γ B : ℝ} {hi : Collision.A+7000 ≤ F}
    {α : Fin 6 → ℝ} {d : 0 ≤ par.A+10*N}

theorem RateControl.intrinsic
    (h : RateControl w X Y ε width η γ par P₀ R₀ N Q L (Sensors.radial _ d F hi) α B)
    (pre : Preset X Y par P₀ N Q) (ql : Q < L) (fl : L ≤ F) :
    IntrinsicControl w X Y ε width η γ par P₀ R₀ N Q L α B := by
  obtain ⟨δ,pδ,k⟩ := h
  obtain ⟨src⟩ := pre.sources (chargeUnit ε) F hi d
  refine ⟨δ,pδ,?_⟩
  filter_upwards [k] with Λ j amp sm C s m
  obtain ⟨a⟩ := m.run.restore src (by norm_num) ql pre.hQ fl
  exact Restoration.readings a fl (j amp sm (Restoration.meter a fl))

theorem IntrinsicControl.sensor
    (h : IntrinsicControl w X Y ε width η γ par P₀ R₀ N Q L α B) (s : Sensors) :
    RateControl w X Y ε width η γ par P₀ R₀ N Q L s α B := by
  obtain ⟨δ,pδ,k⟩ := h
  refine ⟨δ,pδ,?_⟩
  filter_upwards [k] with Λ j amp sm C m
  exact j amp sm m

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
