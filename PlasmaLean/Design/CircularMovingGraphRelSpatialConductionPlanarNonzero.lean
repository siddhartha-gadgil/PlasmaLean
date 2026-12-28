/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterIntegrated

/-! # The nonvanishing cubic time primitive at finite dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}

/-- First send the device scale to infinity, then take the short-time
limit. The order is explicit since no uniform small-time expansion at
finite scale is required. -/
theorem Reading.primitive (a : Reading T C B F g) (p : 0 < T) :
    (∀ h ≤ T, Tendsto (fun n => averaged (F n) h) atTop (𝓝 (averaged g h))) ∧
      Tendsto (averaged g) (𝓝[>] 0) (𝓝 (B/3)) := by
  refine ⟨fun h ht => (a.interval le_rfl ht).div_const _,?_⟩
  have c := clamped_cont p.le a.continuous
  have z : Tendsto (fun h => clamped T g h / h^2) (𝓝[>] 0) (𝓝 B) := by
    apply a.coefficient.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds p)] with h a b
    rw [clamped_eq g ⟨(show 0 < h from a).le,(show h < T from b).le⟩]
  have k := averaged_limit (f := clamped T g) c.continuousOn Filter.EventuallyEq.rfl z
  refine k.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with h ht
  unfold averaged
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t d
  exact clamped_eq g ⟨d.1.le,d.2.trans (show h < T from ht).le⟩

theorem Reading.nonzero (a : Reading T C B F g) (p : 0 < T) (b : B ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      |B|/6 * h^3 < |∫ t in Ioc 0 h, F n t| := by
  obtain ⟨u,v⟩ := a.primitive p
  have m : |B|/6 < |B/3| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [abs_pos.mpr b]
  filter_upwards [v.abs.eventually_const_lt m,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with h k ph ht
  filter_upwards [(u h (show h < T from ht).le).abs.eventually_const_lt k] with n l
  have q : 0 < h := ph
  rwa [averaged,abs_div,abs_of_pos (pow_pos q 3),lt_div_iff₀ (pow_pos q 3)] at l


open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

/-- The metered conduction probe has nonzero integral over every
sufficiently short fixed observation interval at sufficiently large
dilation. The measurement uses a thin neighborhood of the two faces,
with no pointwise traces or sharp cross section required. -/
theorem Growing.nonzero (ex : Growing r α M P) (pe : 0 < ε)
    (short : T ∈ Ioo (0:ℝ) 10) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (φ : ℝ) :
    let B := total x (chargeUnit ε) *
      |Stress.meridional (Forms.torusMap w.v.R w.v.z) w.v.G φ|
    0 < B ∧
    (∃ J : ℝ → ℝ,
      (∀ h ≤ T, Tendsto (fun n => averaged (meridianProbe (r n) T φ) h) atTop (𝓝 (J h))) ∧
      Tendsto J (𝓝[>] 0) (𝓝 (launchImpulse w x y (chargeUnit ε) 1 φ/3))) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      B/24 * h^3 < |∫ t in Ioc 0 h, meridianProbe (r n) T φ t| := by
  intro B
  obtain ⟨C,g,a⟩ := ex.meridian short bd large φ
  obtain ⟨k,z⟩ := launch_nonzero w x y (charge_pos pe).ne' zero_lt_one φ
  have q : |launchImpulse w x y (chargeUnit ε) 1 φ| = B/4 := by
    rw [k]
    unfold B
    ring
  have p := abs_pos.mpr z
  refine ⟨by linarith,⟨_,a.primitive short.1⟩,?_⟩
  have b := a.nonzero short.1 z
  rwa [q,show B/4/6 = B/24 by ring] at b

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
