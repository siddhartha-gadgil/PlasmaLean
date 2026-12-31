/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Quadratic
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Change
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Real

/-! # Uniform constants in the correction estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

def inverseCost (η ρ K : ℝ) := Scale.C η (twistCost ρ K) (1/K)
def growth (K : ℝ) := 3*(K*K)^2 + 2*(K*K) + 2 + K
def stepPrice (η ρ K : ℝ) :=
  let N := inverseCost η ρ K
  let A := growth K
  let L := 3*N + 16*errorCost ρ K * (A*N/reach ρ K)^2
  max 1 (max (A*N*K) (L*K^2))

def allowance (η ρ K : ℝ) := (reach ρ K / 2) / stepPrice η ρ K

theorem step_one (η ρ K : ℝ) : 1 ≤ stepPrice η ρ K := le_max_left _ _
theorem step_pos (η ρ K : ℝ) : 0 < stepPrice η ρ K := one_pos.trans_le (step_one _ _ _)
theorem allowance_pos {ρ K : ℝ} (η : ℝ) (p : 0 < ρ) (k : 1 ≤ K) :
    0 < allowance η ρ K := div_pos (half_pos (reach_pos p k)) (step_pos _ _ _)

namespace Test
variable (a : Test)

theorem amp_upper : amp a.scale (a.K*a.K) ≤ growth a.K := by
  unfold amp growth
  exact add_le_add le_rfl a.bounded

theorem amp_nonneg : 0 ≤ amp a.scale (a.K*a.K) := by
  have p := a.kp
  unfold amp
  positivity

theorem linear :
    amp a.scale (a.K*a.K) * size a.scale ≤ stepPrice a.η a.ρ a.K * a.e / a.δ^12 := by
  have i : 0 < inverseCost a.η a.ρ a.K := a.scale.C_pos
  have b : amp a.scale (a.K*a.K) * inverseCost a.η a.ρ a.K * a.K ≤ stepPrice a.η a.ρ a.K :=
    le_max_of_le_right (le_max_of_le_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a.amp_upper i.le) a.kp.le))
  have t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b a.nonneg)
    (pow_pos a.pos 12).le
  change _ * (inverseCost a.η a.ρ a.K * (a.K*a.e) / a.δ^12) ≤ _
  exact le_trans (le_of_eq (by ring)) t

theorem affordable (h : a.e ≤ allowance a.η a.ρ a.K * a.δ^12) :
    amp a.scale (a.K*a.K) * size a.scale ≤ reach a.ρ a.K / 2 := by
  have t := (div_le_iff₀ (pow_pos a.pos 12)).mpr h
  apply a.linear.trans
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ (step_pos _ _ _)).mp t

theorem square :
    Newton.loss a.scale (a.K*a.K) (reach a.ρ a.K) (errorCost a.ρ a.K) *
      a.scale.e^2 / a.δ^24 ≤ stepPrice a.η a.ρ a.K * a.e^2 / a.δ^24 := by
  have p := a.kp
  have r := reach_pos a.positive a.one
  have x : 0 ≤ 16 * errorCost a.ρ a.K := by
    have q := a.positive
    unfold errorCost costP
    positivity
  have i : 0 < inverseCost a.η a.ρ a.K := a.scale.C_pos
  have u := pow_le_pow_left₀
    (div_nonneg (mul_nonneg a.amp_nonneg i.le) r.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a.amp_upper i.le) r.le) 2
  have L : Newton.loss a.scale (a.K*a.K) (reach a.ρ a.K) (errorCost a.ρ a.K) *
      a.K^2 ≤ stepPrice a.η a.ρ a.K :=
    le_max_of_le_right (le_max_of_le_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left u x)) (sq_nonneg _)))
  apply div_le_div_of_nonneg_right _ (pow_pos a.pos 24).le
  rw [show a.scale.e = a.K*a.e from rfl,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right L (sq_nonneg _)

end Test

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
