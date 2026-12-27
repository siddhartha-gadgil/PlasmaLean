/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCompensatedGradient

/-! # Compensated momentum tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Compensated
open Fields MeasureTheory Set Filter Topology Real Metric Bath
open scoped RealInnerProductSpace

variable {ε C P M : ℝ} {H : ℝ → ℝ} {E : Space}

theorem magnetic (p B E : Space) (α q : ℝ) :
    ⟪p,q • (E + α • cross p B)⟫ = q*⟪p,E⟫ := by
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,
    inner_cross_left_self,mul_zero,add_zero]

theorem equivalent (p : Space) (sm : |g ε H E p| ≤ 1/4) :
    3/4*w ε ‖p‖ ≤ test ε H E p ∧ test ε H E p ≤ 5/4*w ε ‖p‖ := by
  unfold test
  obtain ⟨a,b⟩ := abs_le.mp sm
  constructor <;> nlinarith [wp ε ‖p‖]

/-- Integrated field discrepancy coefficient with one logarithm. -/
theorem integrated {m : Space → ℝ} (pe : 0 < ε) (p : 0 ≤ P) (l : P ≤ C)
    (e : ‖E‖ ≤ C) (c : 1 ≤ C) (pm : 0 ≤ M)
    (mm : Measurable m) (b : ∀ x, m x ∈ Icc 0 M)
    (hyp : ∀ x : Space, 0 < ‖x‖ → ‖x‖ < P →
      DifferentiableAt ℝ (k ε H) ‖x‖ ∧ |k ε H ‖x‖| ≤ C ∧
      |deriv (k ε H) ‖x‖| ≤ C ∧ |g ε H E x| ≤ 1/4) :
    IntegrableOn (fun x => ‖fderiv ℝ (test ε H E) x‖ * m x) (ball (0:Space) P) ∧
    (∫ x in ball (0:Space) P, ‖fderiv ℝ (test ε H E) x‖ * m x) ≤
      cost C*M*(3*volume.real (ball (0:Space) 1)*(P + log (ε^2+P^2)/2 - log ε)) := by
  have cp := zero_lt_one.trans_le c
  have pos : 0 ≤ cost C := by unfold cost; positivity
  have cw : Continuous (w ε) :=
    Continuous.inv₀ (by fun_prop) (fun x => by positivity)
  have cf : Continuous (fun x : Space => envelope ε ‖x‖) := by unfold envelope; fun_prop
  have i : IntegrableOn (fun x : Space => envelope ε ‖x‖) (ball 0 P) :=
    (cf.continuousOn.integrableOn_compact (isCompact_closedBall 0 P)).mono_set
      ball_subset_closedBall
  have h : ∀ᵐ x ∂volume.restrict (ball (0:Space) P),
      ‖fderiv ℝ (test ε H E) x‖ * m x ≤ cost C*M*envelope ε ‖x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (show ∀ᵐ x : Space, x ≠ 0 by simp [ae_iff])]
      with x hx nx
    rw [mem_ball_zero_iff] at hx
    have a := norm_pos_iff.mpr nx
    obtain ⟨d,u,v,s⟩ := hyp x a hx
    have z := gradient_bound a (hx.le.trans l) d u v e c s
    exact (mul_le_mul z (b x).2 (b x).1 ((norm_nonneg _).trans z)).trans_eq (by ring)
  constructor
  · apply (i.const_mul (cost C*M)).mono'
      (((measurable_fderiv ℝ (test ε H E)).norm.mul mm).aestronglyMeasurable)
    filter_upwards [h] with x hx
    rwa [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (b x).1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (polar pe p) (mul_nonneg pos pm))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (norm_nonneg _) (b x).1)
    (i.const_mul _)
  exact h

theorem core_cancel {q κ r : ℝ} {χ : ℝ → ℝ} (hk : 0 < κ) (hr : 0 < r)
    (h : χ r = 1) :
    q + (κ/r^3)*((-q/κ)*χ r*r^3) = 0 := by
  rw [h]
  field_simp
  ring

/-- Explicit hypotheses on the cutoff. No smallness depends on ε. -/
theorem coefficients {χ : ℝ → ℝ} {q κ B b : ℝ} (hk : 0 < κ) (pb : 0 < b)
    (a : ∀ r, |χ r| ≤ 1) (d : ∀ r, 0 < r → DifferentiableAt ℝ χ r)
    (j : ∀ r, 0 < r → |deriv χ r| ≤ B)
    (near : ∀ r, 0 < r → r < b → χ r = 1) (far : ∀ r, 2*b ≤ r → χ r = 0)
    (big : |q|/b*2 ≤ C) (c : 0 ≤ C)
    (s : |-q/κ| ≤ M) (s' : |-q/κ| *(B*P+3) ≤ M)
    (m : M*P ≤ C) (m' : 3*M ≤ C) (small : M*‖E‖*(2*b)^2 ≤ 1/4)
    (ε : ℝ) (x : Space) (p : 0 < ‖x‖) (u : ‖x‖ ≤ P) :
    let H := fun r => (-q/κ)*χ r*r^3
    DifferentiableAt ℝ (k ε H) ‖x‖ ∧ |k ε H ‖x‖| ≤ C ∧
      |deriv (k ε H) ‖x‖| ≤ C ∧ |g ε H E x| ≤ 1/4 ∧
      |q + κ/‖x‖^3*H ‖x‖| ≤ C*‖x‖ := by
  intro H
  obtain ⟨dh,v,w'⟩ := cube p u (d _ p) (a _) (j _ p) (-q/κ)
  have pm := (abs_nonneg _).trans s
  obtain ⟨l,t,n⟩ := slopes p pm (H := H) dh
    (v.trans (mul_le_mul_of_nonneg_right s (by positivity)))
    (w'.trans (mul_le_mul_of_nonneg_right s' (by positivity))) ε
  have kt := t.trans ((mul_le_mul_of_nonneg_left u pm).trans m)
  refine ⟨l,kt,n.trans m',?_,?_⟩
  · rcases le_total ‖x‖ (2*b) with y|y
    · change |k ε H ‖x‖ * ⟪x,E⟫| ≤ _
      rw [abs_mul]
      refine (mul_le_mul t (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)).trans ?_
      refine le_trans ?_ small
      convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le y 2)
        (show 0 ≤ M*‖E‖ by positivity) using 1
      ring
    simp [g,H,far _ y]
  by_cases y : ‖x‖ < b
  · rw [show q+κ/‖x‖^3*H ‖x‖ = 0 from core_cancel hk p (near _ p y),abs_zero]
    exact mul_nonneg c p.le
  have eq : q+κ/‖x‖^3*H ‖x‖ = q*(1-χ ‖x‖) := by
    unfold H
    field_simp
    ring
  rw [eq,abs_mul]
  have z : |1-χ ‖x‖| ≤ 2 := by linarith [abs_sub 1 (χ ‖x‖),abs_one (α := ℝ),a ‖x‖]
  refine (mul_le_mul_of_nonneg_left z (abs_nonneg q)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (not_lt.mp y) c))
  rw [div_mul_eq_mul_div] at big
  exact (div_le_iff₀ pb).mp big

end PlasmaLean.Circular.Construction.Flow.Persist.Compensated
