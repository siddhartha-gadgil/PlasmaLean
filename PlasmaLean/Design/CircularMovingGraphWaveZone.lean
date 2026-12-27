/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone

/-! # Shrinking cones for approximations with a vanishing smoothing radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


/-- D r t measures the discrepancy at time t in the ball of radius r-t.
Each smoothing enlarges a comparison by h. Hence a bound at radius R
is available n iterations inwards as soon as r + n h ≤ R. -/
structure Estimate (D : ℝ → ℝ → ℝ) (T R h C B e : ℝ) : Prop where
  step : 0 ≤ h
  pos : 0 < C
  bound : 0 ≤ B
  error : 0 ≤ e
  range : ∀ r ≤ R, ∀ t ∈ Icc 0 T, D r t ∈ Icc 0 B
  timed : ∀ r ≤ R, ∀ t ∈ Icc 0 T, IntervalIntegrable (D r) volume 0 t
  evolve : ∀ r, r+h ≤ R → ∀ t ∈ Icc 0 T, D r t ≤ e + C * ∫ s in (0:ℝ)..t, D (r+h) s

variable {T R h C B e r t : ℝ} {D : ℝ → ℝ → ℝ}

theorem damped {q : ℝ} (c : 0 < C) (p : 0 ≤ q) (j : 0 ≤ e) :
    e + C * (∫ s in (0:ℝ)..t, (2*e+q)*exp (2*C*s)) ≤
    (2*e+q*(1/2))*exp (2*C*t) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp (by positivity : 2*C ≠ 0),integral_exp,
    mul_zero,exp_zero,smul_eq_mul]
  field_simp
  linarith only [mul_nonneg j (exp_pos (C*2*t)).le,p]

theorem Estimate.iterate (d : Estimate D T R h C B e) (n : ℕ) (fit : r+n*h ≤ R)
    (ht : t ∈ Icc 0 T) : D r t ≤ (2*e+B*(1/2)^n)*exp (2*C*t) := by
  have p := d.pos
  have b := d.bound
  have a := ht.1
  induction n generalizing r t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at fit
    rw [pow_zero,mul_one]
    refine (d.range _ fit _ ht).2.trans (le_trans ?_ (le_mul_of_one_le_right
      (add_nonneg (by have := d.error; positivity) b) (one_le_exp (by positivity))))
    exact le_add_of_nonneg_left (by have := d.error; positivity)
  | succ n ih =>
    rw [Nat.cast_succ] at fit
    have f : r+h+n*h ≤ R := by linarith
    have g : r+h ≤ R := le_trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) d.step)) f
    rw [pow_succ,← mul_assoc B]
    refine (d.evolve r g t ht).trans (le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ p.le)) (damped p (by positivity) d.error))
    exact intervalIntegral.integral_mono_on a (d.timed _ g t ht)
      ((by fun_prop : Continuous _).intervalIntegrable ..)
      (fun _ h => ih f (Icc_subset_Icc_right ht.2 h) h.1)

theorem Estimate.uniform {X : Type*} {l : Filter X} {D : X → ℝ → ℝ → ℝ} {h e : X → ℝ}
    (d : ∀ᶠ i in l, Estimate (D i) T R (h i) C B (e i))
    (bh : Tendsto h l (𝓝 0)) (be : Tendsto e l (𝓝 0))
    (a : r < R) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Icc 0 T, D i r t < ε := by
  have b : Tendsto (fun n : ℕ => B*(1/2)^n*exp (2*C*T)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B).mul_const (exp (2*C*T)))
  obtain ⟨n,hn⟩ := (b.eventually_lt_const p).exists
  have k : Tendsto (fun i => r+n*h i) l (𝓝 r) := by
    simpa only [mul_zero,add_zero] using (bh.const_mul (n:ℝ)).const_add r
  have m : Tendsto (fun i => (2*e i+B*(1/2)^n)*exp (2*C*T)) l
      (𝓝 (B*(1/2)^n*exp (2*C*T))) := by
    simpa only [mul_zero,zero_add] using
      (((be.const_mul 2).add_const (B*(1/2)^n)).mul_const (exp (2*C*T)))
  filter_upwards [d,k.eventually_lt_const a,m.eventually_lt_const hn] with i di q u
  intro t ht
  have e₀ := di.error
  have b₀ := di.bound
  have c₀ := di.pos
  exact (di.iterate n q.le ht).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
      (by positivity))) (by positivity)) u)

theorem Estimate.limit {X : Type*} {l : Filter X} {D : X → ℝ → ℝ → ℝ} {h e : X → ℝ}
    (d : ∀ᶠ i in l, Estimate (D i) T R (h i) C B (e i))
    (bh : Tendsto h l (𝓝 0)) (be : Tendsto e l (𝓝 0)) (a : r < R)
    (ht : t ∈ Icc 0 T) : Tendsto (fun i => D i r t) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ p => ?_,fun _ p => ?_⟩
  · filter_upwards [d] with i di
    exact p.trans_le (di.range r a.le t ht).1
  filter_upwards [Estimate.uniform d bh be a p] with i di
  exact di t ht

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
