/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSix
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteBoundary

/-! # Actual physical density and source for a weighted six-species observation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open Gross.Tree.Kinetic.Joint
variable {k : ℝ} {u : Cuts.Capped W} {w : Space → ℝ}
    {i : Fin 6} {a : ℝ} {b : Calibrated} {P : Parameters}
    {A : PhaseMoment.Field Space} {v : ℝ → Space → Mild.Cell}

def particle (f : ℝ → Space → ReactionLaw.Phase) (i : Fin 6) : PhaseMoment.Field ℝ :=
  fun t x p => 10^20 * f t x (i,p)

def production (k : ℝ) (b : Calibrated) (P : Parameters) (f : ℝ → Space → ReactionLaw.Phase)
    (i : Fin 6) : PhaseMoment.Field ℝ :=
  fun t x p => 10^20 * ReactionLaw.law k b P (f t x) (i,p)

def amountAt (f : ℝ → Space → ReactionLaw.Phase) (i : Fin 6) (w : Space → ℝ) (t : ℝ) (x : Space) :=
  ∫ p, Cuts.part (particle f i) w t x p

def sourceAt (k : ℝ) (b : Calibrated) (P : Parameters) (f : ℝ → Space → ReactionLaw.Phase)
    (i : Fin 6) (A : PhaseMoment.Field Space) (a : ℝ) (w : Space → ℝ) (t : ℝ) (x : Space) :=
  ∫ p, Cuts.forcing (particle f i) (production k b P f i) A
    (fun g z => (a/‖z‖^3)*Bath.AngleTest.lap g z) w t x p

theorem amount_at (h : Daughter u b P v i A a) (k : ℝ) (w : Space → ℝ) :
    amountAt (ReactionLaw.distribution k v) i w = channel k k⁻¹ (u.moment w) := by
  funext t x
  have y : ReactionLaw.Represents u.R (particle (ReactionLaw.distribution k v) i) (pull k k⁻¹ u.f) := by
    intro t x
    have e := ReactionLaw.agrees (m:=k⁻¹) (h.phase (t/k) (back k x))
    simp only [particle,ReactionLaw.distribution,ReactionLaw.population,Operation.restore,mul_left_comm (10^20:ℝ) k⁻¹]
    exact e
  rw [amountAt,channel,Cuts.Capped.moment,PhaseMoment.mean,PhaseMoment.cap,
    ← integral_smul,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [y t x] with z q
  by_cases m : z ∈ ball (0:Space) u.R
  · simp only [Cuts.part,q,indicator_of_mem m,pull,smul_eq_mul]
    ring
  simp [Cuts.part,q,m]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
