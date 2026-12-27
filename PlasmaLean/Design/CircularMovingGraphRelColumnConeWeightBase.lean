/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRays

/-! # Finite speed weights supported on contracting spacetime cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real
variable {T r α : ℝ} {c : Space} {ψ : ℝ × Space → ℝ}

def coneBase (c : Space) (r : ℝ) (z : ℝ × Space) :=
  smoothTransition (r-z.1) * smoothTransition ((r-z.1)^2 - ‖z.2-c‖^2)

def coneHalf (c : Space) (r α : ℝ) (z : ℝ × Space) :=
  exp (-α*z.1) * coneBase c r z

theorem coneBase_smooth (c : Space) (r : ℝ) : ContDiff ℝ 1 (coneBase c r) := by
  have p : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have a : ContDiff ℝ 1 (fun z : ℝ × Space => ‖z.2-c‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (contDiff_snd.sub contDiff_const).inner ℝ (contDiff_snd.sub contDiff_const)
  exact (p.comp (contDiff_const.sub contDiff_fst)).mul
    (p.comp (((contDiff_const.sub contDiff_fst).pow 2).sub a))

theorem coneHalf_smooth (c : Space) (r α : ℝ) : ContDiff ℝ 1 (coneHalf c r α) :=
  (contDiff_const.mul contDiff_fst).exp.mul (coneBase_smooth c r)

theorem coneBase_nonneg (c : Space) (r : ℝ) (z) : 0 ≤ coneBase c r z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

theorem coneHalf_nonneg (c : Space) (r α : ℝ) (z) : 0 ≤ coneHalf c r α z :=
  mul_nonneg (exp_pos _).le (coneBase_nonneg c r z)

theorem coneBase_pos (c : Space) (r : ℝ) (z : ℝ × Space) :
    0 < coneBase c r z ↔ ‖z.2-c‖ + z.1 < r := by
  constructor
  · intro g
    have h := left_ne_zero_of_mul g.ne'
    have k := right_ne_zero_of_mul g.ne'
    have a := lt_of_not_ge (mt smoothTransition.zero_of_nonpos h)
    have b := lt_of_not_ge (mt smoothTransition.zero_of_nonpos k)
    nlinarith [norm_nonneg (z.2-c)]
  intro h
  have a : ‖z.2-c‖ < r-z.1 := by linarith
  exact mul_pos (smoothTransition.pos_of_pos ((norm_nonneg _).trans_lt a))
    (smoothTransition.pos_of_pos (sub_pos.mpr (pow_lt_pow_left₀ a (norm_nonneg _) (by norm_num))))

theorem coneHalf_pos (c : Space) (r α : ℝ) (z : ℝ × Space) :
    0 < coneHalf c r α z ↔ ‖z.2-c‖ + z.1 < r := by
  rw [coneHalf,mul_pos_iff_of_pos_left (exp_pos _),coneBase_pos]

theorem coneBase_dec {s t : ℝ} {x y : Space} (c : Space) (r : ℝ)
    (le : s ≤ t) (d : ‖x-y‖ ≤ t-s) : coneBase c r (t,y) ≤ coneBase c r (s,x) := by
  by_cases h : 0 < coneBase c r (t,y)
  · have g : ‖y-c‖ + t < r := (coneBase_pos c r (t,y)).mp h
    have u : ‖x-c‖ ≤ ‖y-c‖ + (t-s) :=
      by
        rw [show x-c = y-c + (x-y) by abel]
        exact (norm_add_le _ _).trans (add_le_add le_rfl d)
    have j := pow_le_pow_left₀ (norm_nonneg _) u 2
    exact mul_le_mul (smoothTransition.monotone (sub_le_sub_left le _))
      (smoothTransition.monotone (show (r-t)^2 - ‖y-c‖^2 ≤ (r-s)^2 - ‖x-c‖^2 by
        nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr g.le)]))
      (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  exact (le_of_not_gt h).trans (coneBase_nonneg _ _ _)

theorem coneHalf_dec {s t : ℝ} {x y : Space} (c : Space) (r : ℝ) (p : 0 ≤ α)
    (le : s ≤ t) (d : ‖x-y‖ ≤ t-s) : coneHalf c r α (t,y) ≤ coneHalf c r α (s,x) :=
  mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr p)))
    (coneBase_dec c r le d) (coneBase_nonneg _ _ _) (exp_pos _).le
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
