/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionRecovery

/-! # A pointwise bound with explicit dependence on kinetic parameters -/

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


variable {κ : ℝ≥0} {ρ ε η τ b Λ : ℝ}

def amplitude (κ : ℝ≥0) (ρ ε η K₀ : ℝ) :=
  (K₀ * areaCost κ ρ * magneticUnit ε / η) /
    (2*π*ρ*ρ / pulsePermeability)

/-- A sufficient amplitude for a prescribed density ceiling. A comparison
with the launch-dependent cutoff has to be made separately. -/
theorem amplitude_bound {d : Device τ b} (sh : Shape κ ρ d.v d.H) (p : 0 < ρ)
    (he : 0 < ε) (pl : 0 < Λ) (pη : 0 < η) {K₀ : ℝ}
    (a : amplitude κ ρ ε η K₀ < d.l) :
    K₀ * (areaCost κ ρ * (SI.light*Λ)) < η * |linkedSI d ε Λ| := by
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  have pu := magnetic_positive he
  have pd := mul_pos light_pos pl
  unfold amplitude at a
  have g := ((div_lt_iff₀ pk).mp a).trans_le
    ((mul_comm d.l _).le.trans (linked_amplitude d p sh))
  rw [linkedSI,abs_mul,abs_of_pos (div_pos pd pu)]
  have k := mul_lt_mul_of_pos_right ((div_lt_iff₀ pη).mp g) (div_pos pd pu)
  refine lt_of_eq_of_lt ?_ (k.trans_eq (by ring))
  field_simp

/-- For every measured pulse each chosen plane has an exact, time
integrable section current. The usual kinetic plane integral agrees
with it for almost every offset and almost every time. -/
def Currents (d : Device τ b) (κ : ℝ≥0) (ρ ε Λ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
    Sample.Singular L rate →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      let M := cap ε P N L * (areaCost κ ρ * (SI.light*Λ))
      TimeControl r M ∧
      (∀ z ∈ Ioo (-SI.light) SI.light, Law r M z) ∧
      ∀ η : ℝ, 0 < η → amplitude κ ρ ε η (cap ε P N L) < d.l → M < η * |linkedSI d ε Λ|

theorem currents (d : Device τ b) (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (pη : 0 < η) (large : meridianThreshold κ ρ ε (η/18) SI.light < d.l) :
    ∀ᶠ Λ in atTop, Currents d κ ρ ε Λ := by
  have l := light_pos
  filter_upwards [PolarShape.sharp_sections d pr sh he pη large,
    sh.1.meridian d.wall pr le_rfl,eventually_ge_atTop (1/SI.light),
    eventually_ge_atTop (40/ρ)] with Λ k ready sz h
  have e : 1 ≤ SI.light*Λ := by rw [mul_comm]; exact (div_le_iff₀ l).mp sz
  have sub := strip_part (center_mem pr ready.1) ((div_le_iff₀ pr).mp h)
    (show SI.light ≤ SI.light*20 by linarith)
  rw [strip_origin] at sub
  intro c x y P P₀ R N Q L C tol s rate sg r
  have a := (ceiling r sh pr he e).control d.wall he ready sub (k sg r).1
  exact ⟨a,fun _ => a.law,fun _ p => amplitude_bound sh.1 pr he ready.1 p⟩

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
