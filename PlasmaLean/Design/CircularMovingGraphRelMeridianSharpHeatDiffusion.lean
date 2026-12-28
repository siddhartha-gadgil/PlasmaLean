/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatClock

/-! # Positive angular diffusion in the normal velocity -/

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


open Bath

variable {m α : ℝ} {p : Space}

def normal (m : ℝ) (p : Space) := V m p 1

def dispersion (m : ℝ) (p : Space) := ∑ j, rot j (normal m) p ^ 2

theorem normal_smooth (pm : 0 < m) : ContDiff ℝ ∞ (normal m) :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1).contDiff.comp (V_smooth pm)

theorem dispersion_smooth (pm : 0 < m) : ContDiff ℝ ∞ (dispersion m) := by
  apply ContDiff.sum
  intro i _
  exact (rot_smooth (n:=∞) (by simpa using normal_smooth pm) i).pow 2

theorem normal_rot (i : Fin 3) (m : ℝ) (p : Space) :
    rot i (normal m) p = (Collision.H m p)⁻¹ * axisVelocity i p 1 := by
  let F := EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1
  have h := (F.hasFDerivAt.comp_hasDerivAt 0 (orbit_tangent i p)).const_mul (Collision.H m p)⁻¹
  have e : AngleTest.curve (normal m) i p =
      fun s => (Collision.H m p)⁻¹ * F (AngleTest.orbit i p s) := by
    funext s
    have l : ‖AngleTest.orbit i p s‖ = ‖p‖ := (axisRotation i s).norm_map _
    unfold AngleTest.curve normal V Collision.H
    rw [Function.comp_apply,PiLp.smul_apply,smul_eq_mul,l]
    rfl
  rw [rot,e]
  exact h.deriv

theorem dispersion_pos (pm : 0 < m) (h : p 0 ≠ 0) : 0 < dispersion m p := by
  have n : rot 2 (normal m) p ≠ 0 := by
    rw [normal_rot]
    exact mul_ne_zero (inv_ne_zero (Collision.H_pos pm _).ne') h
  exact (sq_pos_of_ne_zero n).trans_le
    (Finset.single_le_sum (f:=fun i => rot i (normal m) p ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 2))

def cut (pa : 0 < a) : ContDiffBump (0:ℝ) := ⟨a,2*a,pa,by linarith⟩

def core (pa : 0 < a) (p : Space) := cut pa (p 0)

theorem core_smooth (pa : 0 < a) : ContDiff ℝ ∞ (core pa) :=
  (cut pa).contDiff.comp (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).contDiff

theorem core_one (pa : 0 < a) (h : |p 0| ≤ a) : core pa p = 1 := by
  apply (cut pa).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs]
  exact h

theorem core_zero (pa : 0 < a) (h : 2*a ≤ |p 0|) : core pa p = 0 := by
  apply (cut pa).zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  exact h

/-- A smooth continuation of the inverse-cube angular coefficient.
It agrees with the true rate wherever the momentum test is nonzero. -/
def rate (pa : 0 < a) (α : ℝ) (p : Space) :=
  α / (√(‖p‖^2 + core pa p))^3

theorem rate_radius (pa : 0 < a) (p : Space) : 0 < ‖p‖^2 + core pa p := by
  by_cases h : p = 0
  · rw [h,core_one pa (by simpa using pa.le)]
    positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (cut pa).nonneg

theorem rate_smooth (pa : 0 < a) (α : ℝ) : ContDiff ℝ ∞ (rate pa α) := by
  unfold rate
  have j := ((contDiff_id.norm_sq ℝ).add (core_smooth pa)).sqrt (fun p => (rate_radius pa p).ne')
  exact contDiff_const.div (j.pow 3) (fun p => pow_ne_zero _ (sqrt_pos_of_pos (rate_radius pa p)).ne')

theorem rate_eq (pa : 0 < a) (h : 2*a ≤ |p 0|) (α : ℝ) : rate pa α p = α / ‖p‖^3 := by
  rw [rate,core_zero pa h,add_zero,sqrt_sq (norm_nonneg _)]

def spread (pa : 0 < a) (m α : ℝ) (p : Space) :=
  (rate pa α p * dispersion m p + core pa p) / 3

theorem spread_smooth (pa : 0 < a) (pm : 0 < m) (α : ℝ) : ContDiff ℝ ∞ (spread pa m α) :=
  (((rate_smooth pa α).mul (dispersion_smooth pm)).add (core_smooth pa)).div_const 3

theorem spread_pos (pa : 0 < a) (pm : 0 < m) (pα : 0 < α) (p : Space) :
    0 < spread pa m α p := by
  have c : 0 < rate pa α p := div_pos pα (pow_pos (sqrt_pos_of_pos (rate_radius pa p)) _)
  apply div_pos _ (by norm_num : (0:ℝ) < 3)
  by_cases h : p 0 = 0
  · rw [core_one pa (by simpa [h] using pa.le)]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg c.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) one_pos
  exact add_pos_of_pos_of_nonneg (mul_pos c (dispersion_pos pm h)) (cut pa).nonneg

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
