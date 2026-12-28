/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsSmooth

/-! # Measurability of motion for translated detectors -/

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
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open GraphMetric.Cuts


open Pulse.Discrepancy.Exterior

theorem motion_cont (w : Fin 6 → ℝ) : Continuous (motion w) := by
  apply readE.continuous.comp
  refine LipschitzWith.continuous (K:=‖w‖₊) (lipschitzWith_iff_norm_sub_le.mpr ?_)
  intro u v
  change ‖cellFlow masses w u - cellFlow masses w v‖ ≤ ‖w‖ * ‖u-v‖
  rw [cellFlow,cellFlow,← integral_sub (flow_int masses_pos w u) (flow_int masses_pos w v),
    L1.norm_eq_integral_norm,mul_comm,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (u-v)).norm.mul_const _)
  filter_upwards [Lp.coeFn_sub u v] with y ey
  simp only [Pi.sub_apply] at ey
  rw [ey,← sub_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (weight_norm masses w masses_pos y) (norm_nonneg _)

def detector (p : Space) (ψ : Space → ℝ) (t : ℝ) :=
  ∫ x, ψ (x-p) * carriers (r.cells t x)

def detectorFlux (p : Space) (ψ : Space → ℝ) (t : ℝ) :=
  ∫ x, fderiv ℝ ψ (x-p) (motion carrierWeight (r.cells t x))

variable {A z : ℝ} {ψ : Space → ℝ} {t : ℝ}

theorem detectorFlux_meas (p : Space) (b : SmoothDetector R z h A ψ) :
    StronglyMeasurable (detectorFlux r p ψ) := by
  have k : StronglyMeasurable (fun y : ℝ × Space => fderiv ℝ ψ (y.2-p)) :=
    ((b.smooth.continuous_fderiv (by simp)).comp
      (show Continuous (fun y : ℝ × Space => y.2-p) by fun_prop)).stronglyMeasurable
  have a := (motion_cont carrierWeight).comp_stronglyMeasurable r.traces.meas
  have f : Continuous (fun y : (Space →L[ℝ] ℝ) × Space => y.1 y.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (f.comp_stronglyMeasurable (k.prodMk a)).integral_prod_right

theorem detector_stocks (sg : Sample.Singular L angle) (p : Space)
    (b : SmoothDetector R z h A ψ) (ht : t ∈ Icc (0:ℝ) 10) :
    detector r p ψ t = detector r p ψ 0 + ∫ s in (0:ℝ)..t, detectorFlux r p ψ s := by
  have c : ContDiff ℝ ∞ (fun x => ψ (x-p)) :=
    b.smooth.comp (contDiff_id.sub contDiff_const)
  have a := source_window c carrier_law.source r.run.whole r.traces r.run.meas sg ht
  simpa only [fderiv_comp_sub,detector,detectorFlux,carriers] using a

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
