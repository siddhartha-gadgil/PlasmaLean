/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxNormalSignal

/-! # Quantitative outward normal electric growth on the two fixed launch faces -/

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

variable {τ β c a : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
    (s : Dilute.Sample d x y a α draw)

theorem vacuum_slopes (ha : 0 < a) :
    (3.5*10^18)/(a^2) < -(charge x (a^2) 0.1)/Gyro.epsVac ∧
    (3.16*10^19)/(a^2) < -(charge x (a^2) 0.9)/Gyro.epsVac := by
  have q := pow_pos ha 2
  obtain ⟨i,o⟩ := inward x d.sharp q
  constructor
  · apply lt_trans _ (div_lt_div_of_pos_right (neg_lt_neg i) Gyro.eps_pos)
    unfold Gyro.epsVac
    field_simp
    norm_num
  apply lt_trans _ (div_lt_div_of_pos_right (neg_lt_neg o) Gyro.eps_pos)
  unfold Gyro.epsVac
  field_simp
  norm_num

structure NormalReading (D : Set Space) (area δ bound : ℝ) : Prop where
  regular : Cuts.Regular (region (a^2) D)
  trace : ∀ b : Probes (region (a^2) D), ∀ t ∈ Icc 0 (a^2*10),
    Tendsto (fun j => -testFlux (b.g j) (DiluteMaxwell.electric a s.run) t / ((a^2)^2*area))
      (𝓝[>] 0) (𝓝 (averageField s.run (a^2) area D t))
  slope : HasDerivWithinAt (averageField s.run (a^2) area D)
    (-(charge x (a^2) δ)/Gyro.epsVac) (Ici 0) 0
  lower : bound/(a^2) < -(charge x (a^2) δ)/Gyro.epsVac
  grows : ∀ᶠ t in 𝓝[>] 0, bound/(a^2)*t < averageField s.run (a^2) area D t

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
