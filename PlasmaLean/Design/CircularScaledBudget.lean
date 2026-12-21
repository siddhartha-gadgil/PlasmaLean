/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftPlan

/-! # Rescaling the initial Newton error while fixing the analytic domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

namespace Budget

variable (d : Budget) (a : ℝ) (pa : 0 < a) (ha : a ≤ 1)

/-- Quadratic iteration squares the scale factor at each step. -/
def scaleError : Budget where
  A := d.A
  B := d.B
  D := d.D
  e := fun n => a^(2^n : ℕ) * d.e n
  ha := d.ha
  hb := d.hb
  hd := d.hd
  hn n := mul_nonneg (pow_nonneg pa.le _) (d.hn n)
  step n := by
    rw [pow_succ (2:ℕ) n,pow_mul]
    exact (mul_le_mul_of_nonneg_left (d.step n) (sq_nonneg _)).trans_eq (by ring)
  small := by
    rw [pow_zero,pow_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left d.small pa.le).trans (by linarith)
  near := by
    rw [pow_zero,pow_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left d.near pa.le).trans (by linarith)

theorem scaled_cost_eq (n : ℕ) :
    (d.scaleError a pa ha).cost n = a^(2^n : ℕ) * d.cost n := by
  simp only [cost,scaleError]
  ring

theorem scaled_cost (n : ℕ) : (d.scaleError a pa ha).cost n ≤ a * d.cost n := by
  rw [scaled_cost_eq]
  have le : a^(2^n : ℕ) ≤ a := pow_le_of_le_one pa.le ha (by positivity)
  exact mul_le_mul_of_nonneg_right le (mul_nonneg d.hd
    (mul_nonneg (pow_nonneg (zero_le_one.trans d.hb) _) (d.hn n)))

theorem scaled_total : (∑' n, (d.scaleError a pa ha).cost n) ≤ a * ∑' n, d.cost n := by
  rw [← tsum_mul_left]
  exact (d.scaleError a pa ha).summable.tsum_le_tsum (d.scaled_cost a pa ha)
    (d.summable.mul_left a)

end Budget

def Schedule.scaleError {s σ e A D r : ℝ} (run : Schedule s σ e A D r)
    (a : ℝ) (pa : 0 < a) (ha : a ≤ 1) : Schedule s σ (a*e) A D r where
  width := run.width
  loss := run.loss
  budget := run.budget.scaleError a pa ha
  init := run.init
  initial := by simp [Budget.scaleError,run.initial]
  pos := run.pos
  unit := run.unit
  room := run.room
  shrink := run.shrink
  floor := run.floor
  next n := by
    change A*(a^(2^n : ℕ)*run.budget.e n)^2/(run.loss n)^24 ≤
      a^(2^(n+1) : ℕ)*run.budget.e (n+1)
    rw [pow_succ (2:ℕ) n,pow_mul]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (run.next n) (sq_nonneg (a^(2^n : ℕ))))
  cost n := by
    rw [Budget.scaled_cost_eq]
    change D*(a^(2^n : ℕ)*run.budget.e n)/(run.loss n)^12 ≤ _
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (run.cost n) (pow_nonneg pa.le _))
  total := by
    refine (run.budget.scaled_total a pa ha).trans (le_trans ?_ run.total)
    exact mul_le_of_le_one_left (tsum_nonneg (fun n =>
      (show 0 ≤ run.budget.cost n from mul_nonneg run.budget.hd
        (mul_nonneg (pow_nonneg (zero_le_one.trans run.budget.hb) _) (run.budget.hn n))))) ha

def Plan.scaleError (q : Plan) (a : ℝ) (pa : 0 < a) (ha : a ≤ 1) : Plan :=
  { q with e := a*q.e, run := q.run.scaleError a pa ha }

theorem Plan.scaled_total (q : Plan) (a : ℝ) (pa : 0 < a) (ha : a ≤ 1) :
    (∑' n, (q.scaleError a pa ha).run.budget.cost n) ≤ a * (q.r/2) :=
  (q.run.budget.scaled_total a pa ha).trans (mul_le_mul_of_nonneg_left q.run.total pa.le)

theorem Allowed.scaleError {q : Plan} {ω : ℝ} (w : Allowed q ω)
    (a : ℝ) (pa : 0 < a) (ha : a ≤ 1) : Allowed (q.scaleError a pa ha) ω :=
  ⟨w.hw,w.rate,w.cost⟩

end PlasmaLean.Circular.CoilControl.Newton
