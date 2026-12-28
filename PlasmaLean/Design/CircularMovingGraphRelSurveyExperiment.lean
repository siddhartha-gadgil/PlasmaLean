/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveyMagnitude

/-! # Comparing sharp traces across different physical settings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample


structure Experiment where
  trace : ℝ → ℝ → ℝ
  kinetic : ℝ → ℝ → ℝ

def Experiment.spend (e : Experiment) (z : ℝ) := amount (e.trace z)

def Experiment.regular (e : Experiment) (z : ℝ) :=
  Integrable (e.trace z) onPulse ∧ e.trace z =ᵐ[onPulse] e.kinetic z

def Permitted {τ b : ℝ} (d : Device τ b) (ε Λ : ℝ) (e : Experiment) : Prop :=
  ∃ (c : ℝ) (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
    (P : Parameters) (P₀ R N Q L C tol : ℝ) (s : Sensors) (rate : Fin 6 → ℝ → ℝ),
    Sample.Singular L rate ∧
    ∃ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      e = ⟨sectionCurrent r,fun z t => amperes r t z⟩

variable {τ b ρ η Λ : ℝ} {κ : ℝ≥0} {d : Device τ b}

def Typical (d : Device τ b) (ε η Λ : ℝ) :=
  ∀ e, Permitted d ε Λ e → Budget e.spend (η*|linkedSI d ε Λ|) ∧
    ∀ᵐ z ∂rangeMeasure, e.regular z

theorem typical (d : Device τ b) (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (pη : 0 < η) (large : meridianThreshold κ ρ ε (η/18) SI.light < d.l) :
    ∀ᶠ Λ in atTop, Typical d ε η Λ := by
  have p : 0 < η/18 := by positivity
  have l := light_pos
  have w := PolarShape.centered d pr sh pr le_rfl he p l large
  filter_upwards [w,currents d sh pr he pη large,eventually_gt_atTop 0] with Λ j law pl
  intro e a
  obtain ⟨c,x,y,P,P₀,R,N,Q,L,C,tol,s,rate,sg,r,rfl⟩ := a
  have m := (law sg r).1
  have k := ((j SI.light ⟨le_rfl,by linarith⟩).2 sg r).1
  obtain ⟨i,v⟩ := m.mass he pl k
  refine ⟨⟨load_nonneg r,i,v.trans_eq (by ring)⟩,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,m.recovery] with z hz n
  have e : (volume : Measure ℝ).restrict (Ioo 0 10) = onPulse :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 10)).mp (m.law hz).integrable, e ▸ n.2⟩


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
