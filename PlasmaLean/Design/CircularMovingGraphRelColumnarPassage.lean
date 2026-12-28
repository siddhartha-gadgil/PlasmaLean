/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnarTransverse

/-! # A passage bound in physical current units -/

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

def observation (t : ℝ) (x : Space) := |densitySI r t (SI.light • x) 1|

def passage (T : ℝ) (J : Set Space) (p : Space) :=
  ∫ t in Ioc 0 T, ∫ x in J, observation r t (x+p)

theorem observation_bound (t : ℝ) (u : Space) :
    observation r t u ≤ carrierSI * carriers (r.cells t u) := by
  have a := density_carriers r t (SI.light • u)
  change _ ≤ carrierSI * carriers (r.cells t (SI.light⁻¹ • SI.light • u)) at a
  rw [inv_smul_smul₀ light_pos.ne'] at a
  exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le _ 1).trans a)

theorem count_local (T : ℝ) (compact : IsCompact J) (p : Space) :
    IntegrableOn (fun t => ∫ x in J, carriers (r.cells t (x+p))) (Ioc 0 T) := by
  let u := fun y : ℝ × Space => carriers (r.cells y.1 (y.2+p))
  have m : StronglyMeasurable u := carriers_cont.comp_stronglyMeasurable
    (r.traces.meas.comp_measurable
      (show Measurable (fun y : ℝ × Space => (y.1,y.2+p)) by fun_prop))
  have : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact.measure_lt_top⟩
  let K := Species.μ.real (allSlots L) * ((par.A+10*N)*‖carrierWeight‖)
  have a : Integrable u ((volume.restrict (Ioc 0 T)).prod (volume.restrict J)) := by
    refine (integrable_const K).mono' m.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => integralTest_bound (φ:=fun z => carrierWeight z.1)
      (r.traces.box y.1 (y.2+p)) (r.traces.support y.1 (y.2+p))
      (fun z _ => norm_le_pi_norm _ z.1)
  exact a.integral_prod_left

theorem passage_bound (T : ℝ) (compact : IsCompact J) (p : Space) :
    passage r T J p ≤ carrierSI * meteredAmount r T J p := by
  unfold meteredAmount
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => integral_nonneg (fun _ => abs_nonneg _))
    ((count_local r T compact p).const_mul _) (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (((count_int r t).comp_add_right p).restrict.const_mul _)
    (ae_of_all _ fun x => observation_bound r t (x+p))
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
