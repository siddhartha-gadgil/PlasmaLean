/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatSample

/-! # The true force and angular operator in a single channel -/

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

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (v : Spatial.Profiles d par f M N D)

theorem stream_cont (smooth : ∀ j, ContDiff ℝ 2 (φ j))
    (ε t : ℝ) (x : Space) (A : Values) (i : Fin 6) :
    Continuous (fun p => streaming masses (charges ε) φ t x A (i,p)) :=
  (streaming_joint masses_pos (charges ε)
    (fun j => (smooth j).of_le (by norm_num)) t).comp
      (show Continuous (fun p : Space => (x,A,(i,p))) by fun_prop)

theorem stream_at (smooth : ∀ j, ContDiff ℝ 2 (φ j))
    (off : ∀ j, j ≠ i → φ j = (fun _ => 0)) (ε t : ℝ) (x : Space) (A : Values) :
    integralTest (streaming masses (charges ε) φ t x A) (f t x) =
      ∫ p, v.f i t x p * streaming masses (charges ε) φ t x A (i,p) ∂PhaseMoment.cap D := by
  refine by_species (v.phase i t x) (f_meas v _ _ _) (f_bound v _ _ _)
    (stream_cont smooth _ _ _ _ _) ?_
  intro j h p
  simp [Transport.streaming,off j h]

theorem spin_at (off : ∀ j, j ≠ i → φ j = (fun _ => 0))
    (angle : Fin 6 → ℝ → ℝ) (t : ℝ) (x : Space) :
    cellLap φ angle (WithLp.toLp 2 (t,x)) (f t x) =
      ∫ p, v.f i t x p *
        (angle i ‖p‖ * AngleTest.lap (fun p => φ i (t,x,p)) p) ∂PhaseMoment.cap D := by
  rw [cellLap,Finset.sum_eq_single i]
  · rw [PhaseMoment.cap,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [v.phase i t x] with p hp
    rw [hp]
    by_cases h : p ∈ ball (0:Space) D <;> simp [cellTest,h]
  · intro j _ h
    simp [cellTest,off j h,AngleTest.lap,AngleTest.curve,Function.comp_def]
  simp

theorem spin_cont (pa : 0 < a) (pr : 0 < R) (pb : 0 < b)
    (pα : 0 < α i) (L T z t : ℝ) (g x : Space) :
    Continuous (fun p : Space => α i / ‖p‖^3 * AngleTest.lap
      (fun w => trial pa pr L T b z α g i i (t,x+g,w)) p) := by
  have c : ContDiff ℝ 2 (fun p =>
      probe pa (Flux.cap pr) L T b z (masses i) (α i) (t,x,p)) :=
    (probe_smooth pa pr pb (masses_pos i) pα L T z).comp (by fun_prop)
  simp_rw [trial_at]
  refine ((rate_smooth pa (α i)).continuous.mul (AngleTest.lap_cont c)).congr ?_
  intro p
  simp only [Pi.mul_apply,probe,packet,lap_const]
  rw [mul_left_comm (rate pa _ _),mul_left_comm (rate pa _ _),
    mul_left_comm (α i / ‖p‖^3),mul_left_comm (α i / ‖p‖^3),rate_lap]

def accel (ε : ℝ) (i : Fin 6) (p : Space) (A : Values) :=
  charges ε i • (readE A.1 + cross (V (masses i) p) (readB A.1 + A.2))

theorem local_sum (pa : 0 < a) (pr : 0 < R) (pb : 0 < b)
    (pα : 0 < α i) (L T z t ε : ℝ) (g x : Space) (A : Values) :
    let φ := trial pa pr L T b z α g i
    let σ := fun j s => α j / s^3
    integralTest (streaming masses (charges ε) φ t (x+g) A) (f t (x+g)) +
      cellLap φ σ (WithLp.toLp 2 (t,x+g)) (f t (x+g)) =
    ∫ p, v.f i t (x+g) p * generator
      (probe pa (Flux.cap pr) L T b z (masses i) (α i)) (masses i) (α i) t x p
        (accel ε i p A) ∂PhaseMoment.cap D := by
  have j := (trial_regular pa pr pb pα L T z g).2
  have k := fun j h => trial_off pa pr L T b z α g (i:=i) (j:=j) h
  dsimp only
  rw [stream_at v j k,spin_at v k,
    ← integral_add (f_int v _ _ _ (stream_cont j _ _ _ _ _))
      (f_int v _ _ _ (spin_cont pa pr pb pα _ _ _ _ _ _))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [←mul_add,Transport.streaming,kick_eq,trial_deriv pa pr pb pα,trial_at,generator,accel]

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
