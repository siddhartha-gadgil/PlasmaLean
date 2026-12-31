/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullContinuum

/-! # Electric response at finite and infinite simultaneous exposures -/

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


open Onset.Exposure Spectral

/-- The regular coefficient at a prescribed simultaneous exposure,
including completely damped species. -/
def cubeJet (r₀ : Physical d L hi a K₀) (A : Fin 6 → ℝ≥0∞) :=
  orbitJet r₀ (Full.decode A)

theorem cubeJet_fixed (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) :
    cubeJet r = cubeJet r₀ := by
  exact rfl

theorem cubeJet_real (r₀ : Physical d L hi a K₀) (α : Fin 6 → ℝ) (t : ℝ) :
    cubeJet r₀ (Full.realTime α t) = fullJet r₀ α t := by
  rw [cubeJet,Full.decode_real,fullJet]

theorem cubeJet_cont (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) :
    Continuous (cubeJet r₀) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt,tendsto_iff_seq_tendsto]
  intro f h
  obtain ⟨R,_,k⟩ := Full.force_bound r₀ m
  refine Full.term_cube (Zₙ:=fun n => Full.driver r₀ (Full.decode (f n)))
    (Z:=Full.driver r₀ (Full.decode A)) h
    (fun _ => (Full.driver_cont r₀ m _).continuousOn) (fun _ _ _ => k _) ?_
  intro s p
  exact (Full.force_cont r₀ m).continuousAt.tendsto.comp
    ((Full.stage_cube p.1).continuousAt.tendsto.comp h)

/-- Arbitrary joint exposure limits, with no bound on any raw rate. -/
theorem full_limit {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {U : Fin 6 → ℝ≥0∞} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k, Tendsto (fun i => ENNReal.ofReal (A i k*T i)) f (𝓝 (U k))) :
    Tendsto (fun i => (T i^2)⁻¹ • Full.remainder (r i) (T i)) f (𝓝 (cubeJet r₀ U)) := by
  have v : Tendsto (fun i => Full.realTime (A i) (T i)) f (𝓝 U) := tendsto_pi_nhds.mpr j
  have e : Tendsto (fun i => (T i^2)⁻¹ • Full.remainder (r i) (T i) - fullJet r₀ (A i) (T i))
      f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,u,k⟩ := full_estimate r₀ m (half_pos y)
    filter_upwards [small.eventually (Ioc_mem_nhdsGT u.1)] with i p
    rw [dist_zero_right]
    exact (k _ (h i) (r i) _ p).trans_lt (half_lt_self y)
  simpa only [Function.comp_def,cubeJet_real,sub_add_cancel,zero_add] using
    e.add ((cubeJet_cont r₀ m).continuousAt.tendsto.comp v)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
