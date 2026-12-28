/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTypical

/-! # A single set of current bounds for all meters at nonnegative rates -/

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



/-- Current conclusions available without invoking angular smoothing,
together with every-time spatial limits if all charged species scatter. -/
def RateReadings {α : Fin 6 → ℝ} (r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s
    (fun i v => α i/v^3) w.W C Λ tol) (width η γ B : ℝ) :=
  Works r.run B ∧
    (∀ t ∈ Icc 0 10, ∀ᵐ z, ∀ᵐ y ∂Species.μ,
      y.2 ∉ closedBall 0 (physical (chargeUnit ε) P₀ Q B) → r.cells t z y = 0) ∧
    AllReadings r width η γ ∧ OffsetReadings r η ∧
    ((∀ i, i ≠ 5 → 0 < α i) → PointReadings r η γ)

def RateControl (w : Device τ β) (X : Rel.Kernel.Zone w.a c 1) (Y : Rel.Kernel.Zone w.a c 0.9)
    (ε width η γ : ℝ) (par : Parameters) (P₀ R₀ N Q L : ℝ) (s : Sensors)
    (α : Fin 6 → ℝ) (B : ℝ) :=
  ∃ δ > 0, ∀ᶠ Λ in atTop, ∀ amp ∈ Icc (0:ℝ) δ, ∀ {C : ℝ}
    (m : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s (fun i v => α i/v^3) w.W C Λ amp),
    RateReadings m width η γ B

theorem RateControl.peaks {α : Fin 6 → ℝ} {width η γ B : ℝ}
    (h : RateControl w X Y ε width η γ par P₀ R₀ N Q L s α B) :
    PeakControl w X Y ε η par P₀ R₀ N Q L s (fun i v => α i/v^3) B := by
  obtain ⟨σ,pσ,k⟩ := h
  refine ⟨σ,pσ,?_⟩
  filter_upwards [k] with Λ a amp sm C m
  obtain ⟨wk,supp,read,_⟩ := a amp sm m
  obtain ⟨I,_,o,sharp,raw,_⟩ := read.2.1
  refine ⟨wk,supp,?_,?_⟩
  · exact fun t ht => (raw t ht).mono fun _ bound =>
      (Real.norm_eq_abs _).trans_lt (bound.trans_lt o)
  intro z hz
  have l := (sharp z hz).1
  refine ⟨fun t ht => (l.bound t ht).trans_lt o,?_⟩
  intro t ht u hu lt
  exact (l.interval ht hu lt).trans_lt (mul_lt_mul_of_pos_right o (sub_pos.mpr lt))

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
