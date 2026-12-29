/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxGaussTest

/-! # The charge reading is the normal flux of the electric field of this pulse -/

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

variable {area δ t : ℝ}

theorem normal_signal (ha : 0 < a) (sub : D ⊆ vessel d (SI.light*s.Λ))
    (b : Probes (region (a^2) D)) (ht : t ∈ Icc 0 (a^2*10)) :
    Tendsto (fun j => -testFlux (b.g j) (DiluteMaxwell.electric a s.run) t / ((a^2)^2*area))
      (𝓝[>] 0) (𝓝 (averageField s.run (a^2) area D t)) := by
  have z : region (a^2) D ⊆ DiluteMaxwell.vessel a s.Λ d.W := preimage_mono sub
  have i := b.gauss z (DiluteMaxwell.electrical ha d.wall.wall.op s.run) ht
  rw [averageField,mul_div_cancel₀ _ (pow_pos ha 2).ne',← div_div]
  exact i.div_const _

theorem normal_slope (ha : 0 < a) (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (sub : D ⊆ vessel d (SI.light*s.Λ)) (f : FaceLaw s.run (a^2) area δ D) :
    HasDerivWithinAt (averageField s.run (a^2) area D)
      (-(charge x (a^2) δ)/Gyro.epsVac) (Ici 0) 0 := by
  have l := pow_pos ha 2
  have b := f.charge_slope.neg.div_const Gyro.epsVac
  have y (t : ℝ) (e : t ∈ Icc 0 (a^2*10)) :
      averageField s.run (a^2) area D t = -(netCharge s.run (a^2) area D t)/Gyro.epsVac := by
    rw [average_eq s.run n u sub l e,mul_div_cancel₀ _ l.ne']
  apply b.congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhdsGE (by positivity : (0:ℝ) < a^2*10)] with t h
    exact y t h
  exact y 0 ⟨le_rfl,by positivity⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
