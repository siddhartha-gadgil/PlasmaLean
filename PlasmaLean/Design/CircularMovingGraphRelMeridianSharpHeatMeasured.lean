/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatEquation

/-! # Spatial integrability and a uniform acceleration bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable {E : Space → Values}

/-- Bounds are imposed directly on the force seen by the measured species. -/
def Acceleration (ε : ℝ) (i : Fin 6) (E : Space → Values) (J : ℝ) : Prop :=
  ∀ᵐ x, ∀ p : Space, ‖accel ε i p (E x)‖ ≤ J

theorem acceleration (ε : ℝ) (i : Fin 6) {H : Space → Space} {Y : MaxwellGroup.State}
    (b : Spatial.Observed.Bound univ H K Y) :
    Acceleration ε i (Transport.pair Y H) (‖charges ε‖ * (K+K)) := by
  filter_upwards [b] with x hx p
  have q := hx (mem_univ _)
  exact (Flux.kick_bound ε i p _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add q.1 q.2) (norm_nonneg _))

theorem accel_size {t : ℝ} (test : Test φ) (sm : ∀ j, ContDiff ℝ 2 (φ j))
    (h : Acceleration ε i E J) :
    ∃ K : ℝ, ∀ᵐ x, ∀ p : Space, ‖Transport.streaming masses (charges ε) φ t x (E x) (i,p)‖ ≤ K := by
  have c := (sm i).continuous_fderiv (by norm_num)
  obtain ⟨C,b⟩ := ((test.supp i).fderiv ℝ).exists_bound_of_continuous c
  refine ⟨C * max 1 J,?_⟩
  filter_upwards [h] with x e p
  have l : ‖((1:ℝ),V (masses i) p,accel ε i p (E x))‖ ≤ max 1 J := by
    rw [Prod.norm_def,Prod.norm_def,norm_one]
    exact max_le (le_max_left _ _) (max_le
      ((V_bound (masses_pos i) p).trans (le_max_left _ _)) ((e p).trans (le_max_right _ _)))
  rw [Transport.streaming,kick_eq]
  exact ((fderiv ℝ (φ i) (t,x,p)).le_opNorm _).trans
    (mul_le_mul (b (t,x,p)) l (norm_nonneg _) ((norm_nonneg _).trans (b (t,x,p))))

variable (v : Spatial.Profiles d par f M N D)

include v in
theorem stream_x (test : Test φ) (sm : ∀ j, ContDiff ℝ 2 (φ j))
    (off : ∀ j, j ≠ i → φ j = (fun _ => 0)) (t : ℝ) (m : Measurable E)
    (h : Acceleration ε i E J) (supp : ∀ x ∉ closedBall (0:Space) r, f t x = 0) :
    Integrable (fun x => integralTest (Transport.streaming masses (charges ε) φ t x (E x)) (f t x)) := by
  have y : Measurable (fun z : Space × Space => v.f i t z.1 z.2) :=
    (v.meas_f i).comp (show Measurable (fun z : Space × Space => ((t,z.1),z.2)) by fun_prop)
  have w := streaming_joint masses_pos (charges ε) (fun j => (sm j).of_le (by norm_num)) t
  have q : Measurable (fun z : Space × Space => v.f i t z.1 z.2 *
      Transport.streaming masses (charges ε) φ t z.1 (E z.1) (i,z.2)) :=
    y.mul (w.measurable.comp (show Measurable (fun z : Space × Space =>
      (z.1,E z.1,i,z.2)) by fun_prop))
  have b : Measurable (fun x => integralTest
      (Transport.streaming masses (charges ε) φ t x (E x)) (f t x)) := by
    simp_rw [stream_at v sm off]
    exact q.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨K,k⟩ := accel_size (t:=t) test sm h
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=closedBall 0 r)
  · refine Integrable.of_bound b.aestronglyMeasurable
      ((M*K) * (PhaseMoment.cap D).real univ) ?_
    filter_upwards [ae_restrict_of_ae k] with x e
    rw [stream_at v sm off]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [f_bound v i t x] with p u
    rw [norm_mul]
    exact mul_le_mul u (e p) (norm_nonneg _) ((norm_nonneg _).trans u)
  intro x hx
  rw [supp x hx,integralTest]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with p e
  rw [e,Pi.zero_apply,zero_mul]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
