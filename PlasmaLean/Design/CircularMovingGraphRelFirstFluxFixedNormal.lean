/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxVacuumReading

/-! # Electric separation at both fixed pressure faces of the same sample -/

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

theorem normal_reading (ha : 1 ≤ a) (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (sub : D ⊆ vessel d (SI.light*s.Λ)) {area δ bound : ℝ}
    (f : FaceLaw s.run (a^2) area δ D)
    (l : bound/(a^2) < -(charge x (a^2) δ)/Gyro.epsVac) :
    NormalReading s D area δ bound := by
  have j := zero_lt_one.trans_le ha
  have p := pow_pos j 2
  have e := normal_slope s j n u sub f
  refine ⟨u.scale (one_le_pow₀ ha),fun b _ t => normal_signal s j sub b t,e,l,?_⟩
  have z : averageField s.run (a^2) area D 0 = 0 := by
    rw [average_eq s.run n u sub p (by constructor <;> positivity)]
    simp [netCharge,f.initial]
  have b := average_limit e z
  filter_upwards [b.eventually (eventually_gt_nhds l),self_mem_nhdsWithin] with t i h
  exact (lt_div_iff₀ (show 0 < t from h)).mp i

/-- At the two fixed launch faces the slope is measured in V/(m s).
Each trace uses the field at a fixed, positive time before taking the
right derivative at the launch. -/
theorem fixed_normal (ha : 1 ≤ a) (n : ∀ i, 0 ≤ α i) :
    let m := SI.light*s.Λ
    NormalReading s (firstBody d m) (m^2*(innerFace d).area) 0.1 (3.5*10^18) ∧
    NormalReading s (secondBody d m) (m^2*(outerFace d).area) 0.9 (3.16*10^19) := by
  intro m
  have j := zero_lt_one.trans_le ha
  have p : 0 < m := mul_pos Spatial.light_pos s.record.protected_core.positive
  obtain ⟨i,o⟩ := regular_pair s.plan.labels.cuts
  obtain ⟨f,g,_⟩ := sample s j n
  obtain ⟨b,c⟩ := vacuum_slopes (x:=x) j
  exact ⟨normal_reading s ha n i (first_interface d p).sub f b,
    normal_reading s ha n o (second_interface d p).sub g c⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
