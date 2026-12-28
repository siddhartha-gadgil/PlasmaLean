/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxMask

/-! # A smooth sign test with controlled glancing error -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


def normal (i : Fin 6) (p : Space) := V (masses i) p 1

theorem normal_smooth (i : Fin 6) : ContDiff ℝ ∞ (normal i) :=
  (contDiff_piLp 2).mp (V_smooth (masses_pos i)) 1

theorem normal_bound (i : Fin 6) (p : Space) : |normal i p| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (V_bound (masses_pos i) p)

def direction (a s : ℝ) := smoothTransition (s/a-1) - smoothTransition ((-s)/a-1)

theorem direction_smooth (a : ℝ) : ContDiff ℝ ∞ (direction a) := by
  have c : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (c.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => s/a-1))).sub
    (c.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ => (-s)/a-1)))

theorem direction_abs (a s : ℝ) : |direction a s| ≤ 1 := by
  rw [direction,abs_le]
  have j (x y : ℝ) : smoothTransition x - smoothTransition y ≤ 1 :=
    (sub_le_self _ (smoothTransition.nonneg y)).trans (smoothTransition.le_one x)
  exact ⟨neg_le_sub_iff_le_add'.mpr (by linarith [j ((-s)/a-1) (s/a-1)]),j _ _⟩

theorem direction_zero (pa : 0 < a) {s : ℝ} (hs : |s| ≤ a) : direction a s = 0 := by
  have k : s/a ≤ 1 := (div_le_one pa).mpr ((le_abs_self _).trans hs)
  have l : (-s)/a ≤ 1 := (div_le_one pa).mpr ((neg_le_abs _).trans hs)
  rw [direction,smoothTransition.zero_of_nonpos (sub_nonpos.mpr k),
    smoothTransition.zero_of_nonpos (sub_nonpos.mpr l),sub_zero]

theorem direction_pos (pa : 0 < a) (s : ℝ) : 0 ≤ direction a s * s := by
  rw [direction]
  rcases le_total 0 s with k|k
  · exact mul_nonneg (sub_nonneg.mpr
      ((smoothTransition.zero_of_nonpos (show -s/a-1 ≤ 0 by
        linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k) pa.le])).le.trans
        (smoothTransition.nonneg _))) k
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
    ((smoothTransition.zero_of_nonpos (show s/a-1 ≤ 0 by
      linarith [div_nonpos_of_nonpos_of_nonneg k pa.le])).le.trans
        (smoothTransition.nonneg _))) k

theorem direction_error (pa : 0 < a) (s : ℝ) :
    |s| ≤ direction a s * s + 2*a := by
  by_cases k : |s| ≤ 2*a
  · exact k.trans (le_add_of_nonneg_left (direction_pos pa s))
  rcases le_abs.mp (le_of_not_ge k) with l|l
  · have j : 1 ≤ s/a-1 := by linarith [(le_div_iff₀ pa).mpr l]
    have b : -s/a-1 ≤ 0 := by rw [neg_div]; linarith
    rw [direction,smoothTransition.one_of_one_le j,smoothTransition.zero_of_nonpos b,
      sub_zero,one_mul,abs_of_nonneg (by linarith)]
    linarith
  have j : 1 ≤ -s/a-1 := by linarith [(le_div_iff₀ pa).mpr l]
  have b : s/a-1 ≤ 0 := by rw [neg_div] at j; linarith
  rw [direction,smoothTransition.one_of_one_le j,smoothTransition.zero_of_nonpos b,
    zero_sub,neg_one_mul,abs_of_nonpos (by linarith)]
  linarith

/-- Test weight for absolute crossings. It vanishes on a neighborhood
of zero momentum, where the angular collision frequency is singular. -/
def gate (e a : ℝ) (i : Fin 6) (p : Space) := |charges e i| * direction a (normal i p)

theorem gate_smooth (e a : ℝ) (i : Fin 6) : ContDiff ℝ ∞ (gate e a i) :=
  contDiff_const.mul ((direction_smooth a).comp (normal_smooth i))

theorem gate_flat (pa : 0 < a) (e : ℝ) (i : Fin 6) :
    ∃ d > (0:ℝ), ∀ p, ‖p‖ ≤ d → gate e a i p = 0 := by
  have z : normal i 0 = 0 := by simp [normal,V]
  obtain ⟨d,pd,k⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (normal i) 0 from
    (normal_smooth i).continuous.continuousAt) a pa
  refine ⟨d/2,half_pos pd,?_⟩
  intro p hp
  have g := k (show dist p 0 < d from (dist_zero_right p).trans_lt (hp.trans_lt (half_lt_self pd)))
  rw [z,dist_zero_right,Real.norm_eq_abs] at g
  rw [gate,direction_zero pa g.le,mul_zero]

theorem gate_norm (e a : ℝ) (i : Fin 6) (p : Space) : ‖gate e a i p‖ ≤ ‖charges e‖ := by
  rw [gate,norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (direction_abs _ _)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (charges e) i)

theorem charge_abs (e : ℝ) (i : Fin 6) : |charges e i| = |e| * carrierWeight i := by
  fin_cases i <;> norm_num [carrierWeight,charges,abs_mul] <;> ring

theorem gate_interval (pa : 0 < a) (e : ℝ) (i : Fin 6) (p : Space) :
    gate e a i p * normal i p ∈ Icc 0 (|e| * carrierWeight i) := by
  rw [gate,mul_assoc,←charge_abs]
  refine ⟨mul_nonneg (abs_nonneg _) (direction_pos pa _),?_⟩
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (direction_abs _ _)).trans
      (normal_bound i p))))

theorem gate_error (pa : 0 < a) (e : ℝ) (i : Fin 6) (p : Space) :
    |charges e i * normal i p| ≤ gate e a i p * normal i p + ‖charges e‖ * (2*a) := by
  rw [abs_mul,gate,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (direction_error pa _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (charges e) i) (by positivity))

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
