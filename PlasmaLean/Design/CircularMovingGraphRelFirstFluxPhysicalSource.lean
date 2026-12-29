/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxPhysicalMoment

/-! # Physical source scaling includes work and the singular angular scattering -/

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

theorem source_at (h : Daughter u b P v i A a) (q : 0 < k) (w : Space → ℝ) :
    sourceAt k b P (ReactionLaw.distribution k v) i (pull k k⁻¹ A) (a/k) w =
      channel k (k⁻¹^2) (cellSource u w) := by
  funext t x
  have y : ReactionLaw.Represents u.R (particle (ReactionLaw.distribution k v) i) (pull k k⁻¹ u.f) := by
    intro t x
    have e := ReactionLaw.agrees (m:=k⁻¹) (h.phase (t/k) (back k x))
    simp only [particle,ReactionLaw.distribution,ReactionLaw.population,Operation.restore,mul_left_comm (10^20:ℝ) k⁻¹]
    exact e
  have j : ReactionLaw.Represents u.R (production k b P (ReactionLaw.distribution k v) i)
      (pull k (k⁻¹^2) u.S) := by
    intro t x
    have e := ReactionLaw.agrees (m:=k⁻¹^2) (h.source (t/k) (back k x))
    simp only [production,ReactionLaw.distribution,ReactionLaw.law_eq _ _ _ q,
      Operation.restore,mul_left_comm (10^20:ℝ) (k⁻¹^2)]
    exact e
  have d : (fun g z => (a/k/‖z‖^3)*Bath.AngleTest.lap g z) = turn k u.Ω := by
    funext g z
    rw [turn,h.scattering]
    ring
  rw [sourceAt,d,channel,cellSource,PhaseMoment.mean,PhaseMoment.cap,
    ← integral_smul,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [y t x,j t x] with z r s
  by_cases m : z ∈ ball (0:Space) u.R
  · simp only [Cuts.forcing,r,s,indicator_of_mem m,pull,turn,map_smul,smul_eq_mul,h.acceleration]
    ring
  simp [Cuts.forcing,r,s,m]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
