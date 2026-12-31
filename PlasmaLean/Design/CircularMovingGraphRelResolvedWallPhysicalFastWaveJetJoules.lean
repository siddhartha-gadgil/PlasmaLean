/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetEnergy

/-! # Quartic physical energy limits with simultaneous changes of pulse and rates -/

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


/-- The directional and whole-space measured electric energies pick out
the same limiting physical jet along every low-exposure path. -/
theorem quartic_joint {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {p q : ℝ} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (pos : ∀ᶠ i in f, 0 < T i)
    (small : Tendsto (fun i => Angular.six (A i) * T i) f (𝓝 0))
    (u : Tendsto (fun i => A i 0) f (𝓝 p))
    (v₁ : Tendsto (fun i => A i 2) f (𝓝 q)) (g : MeasurableSet D) :
    let V := coefficient r₀ p q
    Tendsto (fun i => polarized (r i) D e (T i) / T i^4) f (𝓝 (Sensor.price D e V)) ∧
      Tendsto (fun i => totalJoules (r i) (T i) / T i^4) f (𝓝 (totalPrice V)) := by
  intro V
  have z := Onset.project.continuous.continuousAt.tendsto.comp
    ((joint r₀ m r h pos small u v₁).const_smul (-2:ℝ))
  rw [jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0),active] at z
  have j : Tendsto (fun i => signature (r i) (T i)) f (𝓝 V) := z
  have a : ∀ᶠ i in f, T i ∈ Icc (0:ℝ) 10 := by
    filter_upwards [pos,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))]
      with i a b
    exact ⟨a.le,(le_mul_of_one_le_left a.le (six_one (h i))).trans b.le⟩
  have k := (Sensor.probe D e).continuous.continuousAt.tendsto.comp j
  constructor
  · exact (((k.norm.pow 2).const_mul (pressureUnit*SI.light^3)).div_const 8).congr'
      (a.mono fun i l => (normalized_energy D e (r i) g l).1.symm)
  exact (((j.norm.pow 2).const_mul (pressureUnit*SI.light^3)).div_const 8).congr'
    (a.mono fun i l => (normalized_energy D e (r i) g l).2.symm)

theorem quartic_limit (r : Physical d L hi α K) (m : b.Q ≤ L) (h : ∀ i, 0 ≤ α i)
    (g : MeasurableSet D) :
    let V := coefficient r (α 0) (α 2)
    Tendsto (fun t => polarized r D e t / t^4) (𝓝[>] 0) (𝓝 (Sensor.price D e V)) ∧
      Tendsto (fun t => totalJoules r t / t^4) (𝓝[>] 0) (𝓝 (totalPrice V)) := by
  have z : Tendsto (fun t : ℝ => Angular.six α*t) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← mul_zero (Angular.six α)]
    exact tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact quartic_joint D e (T:=id) r m (fun _ => r) (fun _ => h) eventually_mem_nhdsWithin z
    tendsto_const_nhds tendsto_const_nhds g

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
