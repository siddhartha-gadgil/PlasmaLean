/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatRuns

/-! # Signed kinetic detectors with compact spatial and momentum weights -/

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


open Bath
variable {m γ T : ℝ} {p X q : Space}

/-- Smooth weights for a weak kinetic observation. The angular cutoff
is required only on the momentum weight. Both weights may change sign. -/
structure Detector (a R : ℝ) where
  pa : 0 < a
  ψ : Space → ℝ
  W : Space → ℝ
  xs : ContDiff ℝ ∞ ψ
  ps : ContDiff ℝ ∞ W
  lx : ∀ x, |ψ x| ≤ 1
  lp : ∀ p, |W p| ≤ 1
  support : ∀ x ∉ closedBall (0:Space) (R+1), ψ x = 0
  compact : HasCompactSupport W
  small : ∀ p : Space, |p 0| ≤ 2*a → W p = 0

variable (σ : Detector a R)

theorem Detector.near (h : |p 0| < 2*a) :
    σ.W =ᶠ[𝓝 p] (fun _ => 0) := by
  have c : Continuous (fun x : Space => |x 0|) := by fun_prop
  exact ((c.tendsto p).eventually (gt_mem_nhds h)).mono fun x k => σ.small x (le_of_lt k)

theorem rate_lap (m γ s b y : ℝ) (p : Space) :
    γ / ‖p‖^3 * AngleTest.lap
      (profile σ.W (spread σ.pa m γ) (normal m) s b y) p =
    rate σ.pa γ p * AngleTest.lap
      (profile σ.W (spread σ.pa m γ) (normal m) s b y) p := by
  by_cases h : 2*a ≤ |p 0|
  · rw [rate_eq σ.pa h]
  rw [profile_lap_zero (σ.near (not_le.mp h)),mul_zero,mul_zero]

theorem principal (m γ : ℝ) (p : Space) :
    σ.W p * 3 * spread σ.pa m γ p = σ.W p * rate σ.pa γ p * dispersion m p := by
  rcases le_total (2*a) |p 0| with h|h
  · rw [spread,core_zero σ.pa h]
    ring
  rw [σ.small p h]
  simp

theorem packet_residual (pm : 0 < m) (pg : 0 < γ) (pb : 0 < b) (h : t ≤ T)
    (z : ℝ) (X p q : Space) :
    let D := spread σ.pa m γ
    let v := normal m
    let u := variance D (T-t) b p
    let y := shift v (T-t) (X 1-z) p
    generator (packet σ.ψ σ.W D v T b z) m γ t X p q =
      residual (drift σ.ψ σ.W D v X p (V m p) q) (T-t) u y +
        σ.ψ X * rate σ.pa γ p * ∑ i, residual (rotations σ.W D v i p) (T-t) u y := by
  dsimp only
  have d := spread_smooth σ.pa pm γ
  have pos := spread_pos σ.pa pm pg
  rw [generator,packet_deriv σ.xs σ.ps d (normal_smooth pm) pos pb h rfl]
  change _ + _ * AngleTest.lap (fun w => σ.ψ X *
    profile σ.W (spread σ.pa m γ) (normal m) (T-t) b (X 1-z) w) p = _
  rw [lap_const,mul_left_comm (γ / ‖p‖^3) (σ.ψ X),rate_lap,
    profile_lap σ.ps d pm pos pb (sub_nonneg.mpr h)]
  rw [mul_assoc (σ.ψ X) (σ.W p) 3,mul_assoc (σ.ψ X) _ (spread σ.pa m γ p),principal]
  ring

theorem by_price (pm : 0 < m) (pg : 0 < γ) (pb : 0 < b) (h : t ≤ T)
    (z : ℝ) (X p q : Space) :
    let D := spread σ.pa m γ
    |generator (packet σ.ψ σ.W D (normal m) T b z) m γ t X p q| ≤
      price σ.ψ σ.W D σ.pa m γ (X,p,q) *
        remainder (T-t) (variance D (T-t) b p) (shift (normal m) (T-t) (X 1-z) p) := by
  dsimp only
  rw [packet_residual σ pm pg pb h]
  let u := variance (spread σ.pa m γ) (T-t) b p
  let y := shift (normal m) (T-t) (X 1-z) p
  have g (w : Fin 5 → ℝ) : |residual w (T-t) u y| ≤
      (∑ j, |w j|) * remainder (T-t) u y :=
    residual_bound (fun j => Finset.single_le_sum (f:=fun i => |w i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (sub_nonneg.mpr h) _ _
  unfold price
  dsimp only
  rw [add_mul,mul_assoc |σ.ψ X * rate σ.pa γ p|]
  refine (abs_add_le _ _).trans (add_le_add (g _) ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => g _)


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
