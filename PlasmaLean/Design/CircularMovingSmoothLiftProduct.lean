/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftLower

/-! # Finite differences of the full translated vector displacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


namespace Frequency

private theorem product_component {n : ℕ} (hs : 5 ≤ n+1)
    {β : ℝ → ℝ} (cb : ContDiff ℝ ∞ β) (kb : HasCompactSupport β)
    (x : ScalarModes) {e : Plane} (he : ∀ k, |angularRate k e| ≤ R k 0)
    {m : Plane → Space} (cm : ContDiff ℝ ∞ m)
    (a b : ℕ) (eq : a+b=n+1) (r : ℝ) :
    BoxSquare n r (fun j p =>
      (angularDifference (damped (n+1) β x) e (dyStep j) b p.1 p.2).re •
        angularWeight m e (dyStep j) a (b • dyStep j) p.2) := by
  let W := fun j => angularWeight m e (dyStep j) a (b • dyStep j)
  let F := fun j => angularDifference (damped (n+1) β x) e (dyStep j) b
  let V := fun j (p : BoxPoint) => (F j p.1 p.2).re • W j p.2
  have cw (j) : ContDiff ℝ 1 (W j) := (angularWeight_smooth cm _ _ _ _).of_le (by simp)
  have cf (j) := angularDifference_smooth (damped_smooth cb kb hs x) e (dyStep j) b
  have cv (j) : ContDiff ℝ 1 (V j) := (Complex.reCLM.contDiff.comp (cf j)).smul
    ((cw j).comp contDiff_snd)
  let c := realCoeff (amplitude (n+1) x)
  have hc : Summable (fun k => (R k 0 ^ (n+1) * ‖c k‖)^2) := by
    have hz : 4 ≤ n+1 := by omega
    simpa only [loadCoeff_synthesis hz] using loadCoeff_synthesis_summable hz x
  obtain ⟨ig,sm⟩ := lower_lift cb kb hc he a b eq
  obtain ⟨C,_,bd⟩ := angularWeight_bound cm e a b
  refine ⟨cv,(sm.mul_left (6*C^2*(2*π)^2)).of_nonneg_of_le ?_ ?_⟩
  · exact fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => by unfold flatCost; positivity)
  intro j
  have cp := compact_cellBand r
  have le : (∫ p in cellBand r, flatCost (V j) p) ≤
      6 * (C * dyStep j ^ a)^2 * ∫ p in cellBand r, boxFirst (F j) p := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (flatCost_integrable (cv j) r)
      ((continuous_const.mul (boxFirst_continuous (cf j))).continuousOn.integrableOn_compact cp)
      cp.measurableSet
    exact fun p hp => weighted_motion_point (cw j) (cf j) p (bd j p.2 hp.2).1 (bd j p.2 hp.2).2
  refine (mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left
    (box_cylinder_le (cf j) (ig j) r) (by positivity))) (by positivity)).trans ?_
  change _ ≤ 6*C^2*(2*π)^2 * (((2:ℝ)^j)^(2*n+1) * (dyStep j ^ a)^2 *
    (∫ t, cylinderFirst (F j) t))
  exact le_of_eq (by unfold F damped; ring)

private theorem product_rule {n : ℕ} {r : ℝ} (s : ℕ)
    (v : ℕ → BoxPoint → ℝ → ℝ) (w : ℕ → BoxPoint → ℝ → Space)
    (p : ∀ a b : ℕ, a+b=s → BoxSquare n r (fun j q =>
      (Δ_[dyStep j] ^[b] (v j q) 0) • (Δ_[dyStep j] ^[a] (w j q) (b • dyStep j)))) :
    BoxSquare n r (fun j q => Δ_[dyStep j] ^[s] (fun t => v j q t • w j q t) 0) := by
  induction s generalizing v w with
  | zero => simpa using p 0 0 rfl
  | succ s ih =>
    have x := ih v (fun j q => Δ_[dyStep j] (w j q)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply] using p (a+1) b (by omega))
    have y := ih (fun j q => Δ_[dyStep j] (v j q)) (fun j q t => w j q (t+dyStep j)) (by
      intro a b e
      simpa only [Function.iterate_succ_apply,fwdDiff_iter_comp_add,add_smul,one_smul]
        using p a (b+1) (by omega))
    have eq (j q) : Δ_[dyStep j] (fun t => v j q t • w j q t) =
        (fun t => v j q t • Δ_[dyStep j] (w j q) t) +
        (fun t => Δ_[dyStep j] (v j q) t • w j q (t+dyStep j)) := by
      funext t
      simp only [fwdDiff,Pi.add_apply,smul_sub,sub_smul]
      abel
    simp only [Function.iterate_succ_apply,eq,fwdDiff_iter_add,Pi.add_apply]
    exact x.add y

private theorem real_diff (F : ℝ → ℂ) (h : ℝ) (n : ℕ) (t : ℝ) :
    Δ_[h] ^[n] (fun z => (F z).re) t = (Δ_[h] ^[n] F t).re := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',fwdDiff,ih,Complex.sub_re]

/-- Full translation of both the scalar displacement and its vector direction. -/
theorem translated_box_square {n : ℕ} (hs : 5 ≤ n+1)
    {β : ℝ → ℝ} (cb : ContDiff ℝ ∞ β) (kb : HasCompactSupport β)
    (x : ScalarModes) {e : Plane} (he : ∀ k, |angularRate k e| ≤ R k 0)
    {m : Plane → Space} (cm : ContDiff ℝ ∞ m) (r : ℝ) :
    BoxSquare n r (fun j p => Δ_[dyStep j] ^[n+1] (fun t =>
      (damped (n+1) β x p.1 (p.2+t • e)).re • m (p.2+t • e)) 0) := by
  apply product_rule (n+1) (fun _ p t => (damped (n+1) β x p.1 (p.2+t • e)).re)
    (fun _ p t => m (p.2+t • e))
  intro a b eq
  simp only [real_diff]
  exact product_component hs cb kb x he cm a b eq r

end Frequency
end PlasmaLean.Circular.Construction.Flow.Persist
