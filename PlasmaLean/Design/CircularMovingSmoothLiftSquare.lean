/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialSquare
public import PlasmaLean.Design.CircularMovingSmoothLiftDifference

/-! # Endpoint square function for the damped collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff

private theorem difference_nonneg {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b)
    (kb : HasCompactSupport b) (a : FaceMode → ℂ) (d : Plane) (h : ℝ) (n : ℕ) :
    0 ≤ ∫ t, cylinderFirst (angularDifference (dampedSeries b a) d h n) t := by
  apply integral_nonneg_of_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff,measure_singleton]] with t ht
  obtain ⟨m,hm⟩ := (damped_truncated kb a ht).exists
  let c := fun k => a k * differenceFactor d h k ^ n
  let F := angularDifference (dampedSeries b a) d h n
  have eq : F =ᶠ[𝓝 t] collar (square m) c b := by
    rw [show collar (square m) c b = _ from (angularDifference_collar (square m) a b d h n).symm]
    filter_upwards [hm] with r hr
    funext q
    simp only [F,angularDifference,hr]
  have der (q : Plane) : deriv (fun r => F r q) t =
      deriv (fun r => collar (square m) c b r q) t :=
    (eq.fun_comp (fun z => z q)).deriv_eq
  change 0 ≤ cylinderFirst F t
  simp only [cylinderFirst,der,eq.self_of_nhds]
  exact collar_nonneg _ _ (cb.differentiable (by simp)) t

/-- Half an angular derivative beyond n, measured in the collar energy,
costs only the order n+1 boundary mass. -/
theorem damped_square {n : ℕ} {b : ℝ → ℝ} (cb : ContDiff ℝ ∞ b) (kb : HasCompactSupport b)
    (a : FaceMode → ℂ) (d : Plane) (hd : ∀ k, |angularRate k d| ≤ R k 0)
    (ha : Summable fun k => (R k 0 ^ (n+1) * ‖a k‖)^2) :
    let A := fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
      (∫ t, cylinderFirst (angularDifference (dampedSeries b a) d ((2:ℝ)^j)⁻¹ (n+1)) t)
    Summable A ∧ (∑' j, A j) ≤ profileEnergy b 1 * ((4^(n+1)+4) *
      ∑' k, (R k 0 ^ (n+1) * ‖a k‖)^2) := by
  intro A
  let B := fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
    (∑' k, R k 0 * ‖a k‖^2 * (2-2*cos (angularRate k d*((2:ℝ)^j)⁻¹))^(n+1))
  have p : 0 ≤ profileEnergy b 1 := integral_nonneg fun _ => by dsimp; positivity
  have pos (j) : 0 ≤ A j :=
    mul_nonneg (by positivity) (difference_nonneg cb kb _ _ _ _)
  have le (j) : A j ≤ profileEnergy b 1 * B j := by
    unfold B
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (damped_difference_bound cb kb a d _ _
      (phase_single ha _ _)).2 (by positivity)
  obtain ⟨s,m⟩ := phaseMass_sum hd ha
  have sm := (s.mul_left (profileEnergy b 1)).of_nonneg_of_le pos le
  refine ⟨sm,(sm.tsum_le_tsum le (s.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left m p

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
