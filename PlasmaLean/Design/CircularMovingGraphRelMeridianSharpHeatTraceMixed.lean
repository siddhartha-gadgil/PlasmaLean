/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceTest

/-! # Cancellation on a signed kinetic observable -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

theorem spin_cont (pb : 0 < b) (pα : 0 < α i) (T z t : ℝ) (x : Space) :
    Continuous (fun p : Space => α i / ‖p‖^3 * AngleTest.lap
      (fun w => trial σ T b z α i i (t,x,w)) p) := by
  have c : ContDiff ℝ 2 (fun p => probe σ T b z (masses i) (α i) (t,x,p)) :=
    (probe_smooth σ pb (masses_pos i) pα T z).comp (by fun_prop)
  simp_rw [trial_at]
  refine ((rate_smooth σ.pa (α i)).continuous.mul (AngleTest.lap_cont c)).congr ?_
  intro p
  simp only [Pi.mul_apply,probe,packet,lap_const]
  rw [mul_left_comm (rate σ.pa _ _),mul_left_comm (rate σ.pa _ _),
    mul_left_comm (α i / ‖p‖^3),mul_left_comm (α i / ‖p‖^3),rate_lap]

theorem local_sum (v : Spatial.Profiles d par f M N D)
    (pb : 0 < b) (pα : 0 < α i) (T z t ε : ℝ) (x : Space) (A : Values) :
    let φ := trial σ T b z α i
    let δ := fun j s => α j / s^3
    integralTest (streaming masses (charges ε) φ t x A) (f t x) +
      cellLap φ δ (WithLp.toLp 2 (t,x)) (f t x) =
    ∫ p, v.f i t x p * generator (probe σ T b z (masses i) (α i)) (masses i) (α i) t x p
        (accel ε i p A) ∂PhaseMoment.cap D := by
  have j := (trial_regular σ pb pα T z).2
  have k := fun j h => trial_off σ T b z α (i:=i) (j:=j) h
  dsimp only
  rw [stream_at v j k,spin_at v k,
    ← integral_add (f_int v _ _ _ (stream_cont j _ _ _ _ _))
      (f_int v _ _ _ (spin_cont σ pb pα _ _ _ _))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [←mul_add,Transport.streaming,kick_eq,trial_at,generator,accel]

theorem mixed_bound (pα : 0 < α i) (D J : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → t ∈ Icc (0:ℝ) 10 → T-t ∈ Ioc (0:ℝ) 1 →
      ∀ {M N : ℝ} {f : ℝ → Space → Cell} {d : Calibrated} {par : Parameters},
      Spatial.Profiles d par f M N D → 0 ≤ M →
      ∀ {E : Space → Values} {ε : ℝ}, Measurable E → Acceleration ε i E J →
      ∀ {r : ℝ}, (∀ x ∉ closedBall (0:Space) r, f t x = 0) →
      ∀ z : ℝ,
        let φ := trial σ T b z α i
        let δ := fun j s => α j / s^3
        Integrable (diffusion δ f φ t) →
        ‖(∫ x, motion ε E f φ t x) + ∫ x, diffusion δ f φ t x‖ ≤
          (PhaseMoment.cap D).real univ * (M * (C / √(T-t))) * (sheetArea R * cost) := by
  obtain ⟨C,pC,h⟩ := generator_bound σ (masses_pos i) pα D J
  refine ⟨C,pC,?_⟩
  intro t T b pb ht s M N f d par v pm E ε m ac r off z φ δ ok
  obtain ⟨reg,j⟩ := trial_regular σ pb pα T z
  have e := fun y h => trial_off σ T b z α (i:=i) (j:=y) h
  have u : Integrable (motion ε E f φ t) := stream_x v reg j e t m ac off
  rw [← integral_add u ok]
  let B := probe σ T b z (masses i) (α i)
  let G := fun x p => generator B (masses i) (α i) t x p (accel ε i p (E x))
  have eq (x) : motion ε E f φ t x + diffusion δ f φ t x =
      ∫ p, v.f i t x p * G x p ∂PhaseMoment.cap D :=
    local_sum σ v pb pα T z t ε x (E x)
  simp_rw [eq]
  refine product_bound (R:=R) σ.pa (masses_pos i) pα pb (T-t) z pm
    (div_nonneg pC (sqrt_nonneg _)) (F:=v.f i t) (G:=G) ?_
  filter_upwards [ac] with x hx
  filter_upwards [f_bound v i t x,ae_restrict_mem measurableSet_ball] with p hp l
  refine ⟨hp,?_⟩
  rw [Real.norm_eq_abs]
  exact h pb ht s z x p _ (mem_ball_zero_iff.mp l).le (hx p)


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
