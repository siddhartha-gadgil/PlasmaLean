/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionTotal

/-! # Self-energy limits for arbitrary simultaneous scattering scales -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Spectral.Full (realTime)

theorem selfEnergy_limit {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {U : Fin 6 → ℝ≥0∞} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k : Fin 6, k = 0 ∨ k = 2 →
      Tendsto (fun i => ENNReal.ofReal (A i k*T i)) f (𝓝 (U k))) :
    Tendsto (fun i => (selfEnergy (r i) 0 - selfEnergy (r i) (T i))/T i^2) f
      (𝓝 (selfLoss d U)) := by
  let z i k := if k = 0 ∨ k = 2 then realTime (A i) (T i) k else U k
  have l : Tendsto z f (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases e : k = 0 ∨ k = 2
    · simp only [z,ite_eq_left e]
      exact j _ e
    simp only [z,ite_eq_right e]
    exact tendsto_const_nhds
  have g : Tendsto (fun i => selfLoss d (z i)) f (𝓝 (selfLoss d U)) :=
    (selfLoss_cont d).continuousAt.tendsto.comp l
  have e : Tendsto (fun i => (selfEnergy (r i) 0 - selfEnergy (r i) (T i))/T i^2 -
      selfLoss d (z i)) f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,u,k⟩ := selfEnergy_law r₀ m (half_pos y)
    filter_upwards [small.eventually (Ioc_mem_nhdsGT u.1)] with i p
    have e : selfLoss d (z i) = selfLoss d (realTime (A i) (T i)) := by
      exact congrArg (pressureUnit * SI.light^3 * ·) (Moment.retainedLoss_only d (z i)
        (realTime (A i) (T i)) (by simp [z]) (by simp [z]))
    have q := pow_pos p.1 2
    rw [Real.dist_eq,sub_zero,e,div_sub' q.ne',abs_div,abs_of_pos q,mul_comm (T i^2)]
    exact ((div_le_iff₀ q).mpr (k _ (h i) (r i) _ p)).trans_lt (half_lt_self y)
  simpa only [sub_add_cancel,zero_add] using e.add g

theorem electricGain_limit {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {U : Fin 6 → ℝ≥0∞} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k : Fin 6, k = 0 ∨ k = 2 →
      Tendsto (fun i => ENNReal.ofReal (A i k*T i)) f (𝓝 (U k))) :
    Tendsto (fun i => totalJoules (r i) (T i) / T i^2) f (𝓝 (electricGain d U)) := by
  have k := (self_limit r₀ m r h small j).sub (selfEnergy_limit r₀ m r h small j)
  rw [selfLoss_eq,sub_sub_cancel] at k
  refine k.congr (fun i => ?_)
  rw [selfEnergy_launch,selfEnergy,← sub_div]
  ring

theorem saturated_balance (d : Loaded b W S w Λ) {A : Fin 6 → ℝ≥0∞}
    (p : A 0 = ⊤) (q : A 2 = ⊤) :
    selfLoss d A = 0 ∧ magneticLoss d A = pressureUnit * SI.light^3 / 2 * ‖entry d‖^2 ∧
    electricGain d A = pressureUnit * SI.light^3 / 2 * ‖entry d‖^2 := by
  refine ⟨(selfLoss_bounds d A).2.mpr (.inr ⟨p,q⟩),?_,?_⟩
  · rw [magneticLoss,Moment.crossLoss_top d p q]
    ring
  rw [electricGain,Moment.endpoint_top d p q]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
