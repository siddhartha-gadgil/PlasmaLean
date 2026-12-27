/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazardComparison

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S s t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

def survive (u : ℝ → X → ℝ) (v : ℝ → Y → ℝ) (t : ℝ) (z : X × Y) :=
  u t z.1 * v t z.2

def squares (μ : Measure X) (ν : Measure Y) (k : X × Y → ℝ) :=
  (∫ x, (∫ y, k (x,y) ∂ν)^2 ∂μ) + ∫ y, (∫ x, k (x,y) ∂μ)^2 ∂ν

variable (d : Depletion μ ν q S k u v)
include d

theorem initial_squares :
    effective μ ν q k u v 0 = q/2*squares μ ν k/(∫ z, k z ∂μ.prod ν) := by
  have z := left_mem_Icc.mpr d.duration.1
  obtain ⟨a,ba⟩ := marginal_data d z
  obtain ⟨b,bb⟩ := marginal_data d.flip z
  simp only [marginal,d.init₁,d.init₂,mul_one,Prod.swap_prod_mk] at a b ba bb
  unfold marginal at a b
  simp only [d.init₁,d.init₂,mul_one,Prod.swap_prod_mk] at a b
  have i : Integrable k (μ.prod ν) :=
    .of_bound d.kernel.aestronglyMeasurable 16.9 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.range x).1]; exact (d.range x).2)
  have ia := i.mul_bdd (a.comp_fst ν).aestronglyMeasurable (ae_of_all _ fun w => ba w.1)
  have ib := i.mul_bdd (b.comp_snd μ).aestronglyMeasurable (ae_of_all _ fun w => bb w.2)
  rw [effective_initial d]
  unfold selected squares
  rw [integral_add ia ib,integral_prod _ ia,integral_prod_symm _ ib]
  simp only [integral_mul_const,sq]

theorem initial_sharp
    (m : let m₀ := (∫ z, k z ∂μ.prod ν) + 0.00034
         squares μ ν k ≤ 1.000031 * (2*m₀^2 + 0.16*(27-m₀^2) +
           0.362*(26*m₀)^2/337.5)) :
    effective μ ν q k u v 0 ≤ 0.043 := by
  rw [initial_squares d,div_le_iff₀ (by linarith [d.average.1] : 0 < ∫ z, k z ∂μ.prod ν)]
  have pos : 0 ≤ squares μ ν k :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have step := mul_le_mul_of_nonneg_right
    (by linarith [d.scale.2] : q/2 ≤ 0.005) pos
  exact step.trans (by
    dsimp only at m
    have p : ∀ r : ℝ, r ∈ Ico 2.54 2.71 → 0.005 * (1.000031 * (2*(r+0.00034)^2 + 0.16*(27-(r+0.00034)^2) + 0.362*(26*(r+0.00034))^2/337.5)) ≤ 0.043*r := by
      intro r hr
      have v := mul_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hr.2.le)
      ring_nf at v ⊢
      linarith only [hr.1,hr.2,v]
    exact (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 0.005)).trans (p _ d.average))

theorem survive_bounds (ht : t ∈ Icc 0 S) (z : X × Y) :
    survive u v t z ∈ Icc 0.17 1 := by
  have a := d.fraction ht z.1
  have b := d.flip.fraction ht z.2
  exact ⟨le_trans (by norm_num : (0.17:ℝ) ≤ 0.42*0.42)
    (mul_le_mul a.1 b.1 (by norm_num) (by linarith [a.1])),
    (mul_le_of_le_one_left (by linarith [b.1] : 0 ≤ v t z.2) a.2).trans b.2⟩

theorem survive_log (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (z : X × Y) :
    Real.log (survive u v s z) - (t-s)*hazard μ ν q k u v s z ≤
      Real.log (survive u v t z) := by
  have p (r) (hr : r ∈ Icc 0 S) : 0 < survive u v r z :=
    lt_of_lt_of_le (by norm_num) (survive_bounds d hr z).1
  rw [← Real.exp_le_exp,Real.exp_sub,Real.exp_log (p s hs),Real.exp_log (p t ht),
    div_eq_mul_inv,← Real.exp_neg,← neg_mul]
  unfold survive hazard
  rw [mul_add,Real.exp_add]
  have u1 := survival_support d hs ht z.1
  have v1 := survival_support d.flip hs ht z.2
  convert mul_le_mul u1 v1
    (mul_nonneg ((d.dv s hs).2 _) (Real.exp_pos _).le) ((d.du t ht).2 _) using 1
  ring

theorem survive_power (ht : t ∈ Icc 0 S) {p : ℝ} (hp : p ∈ Icc 0 1) (z : X × Y) :
    survive u v (p*t) z ≤ survive u v t z ^ p := by
  have hr : p*t ∈ Icc 0 S := ⟨mul_nonneg hp.1 ht.1,
    (mul_le_of_le_one_left ht.1 hp.2).trans ht.2⟩
  have pos (r) (h : r ∈ Icc 0 S) : 0 < survive u v r z :=
    lt_of_lt_of_le (by norm_num) (survive_bounds d h z).1
  rw [Real.rpow_def_of_pos (pos t ht),← Real.log_le_log_iff (pos _ hr) (Real.exp_pos _),
    Real.log_exp]
  have e := survive_log d hr (left_mem_Icc.mpr d.duration.1) z
  rw [show survive u v 0 z = 1 by simp [survive,d.init₁,d.init₂],Real.log_one] at e
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (survive_log d hr ht z) hp.1]


theorem rate_floor {G : ℝ} (hg : effective μ ν q k u v 0 ≤ G) (ht : t ∈ Icc 0 S) :
    0.005715 * Real.exp (-G*t) ≤ eventRate μ ν q k u v t := by
  have z := left_mem_Icc.mpr d.duration.1
  have b := (d.rate z).1
  rw [mul_zero,Real.exp_zero,mul_one] at b
  have w := rate_support d z ht
  rw [sub_zero] at w
  exact le_trans (by
    rw [mul_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hg ht.1])) b
      (by norm_num) (Real.exp_pos _).le) w

theorem survive_mean {G : ℝ} (hg : effective μ ν q k u v 0 ≤ G) (ht : t ∈ Icc 0 S) :
    -(t*G)*(∫ z, k z ∂μ.prod ν) ≤
      ∫ z, k z * Real.log (survive u v t z) ∂μ.prod ν := by
  have i : Integrable k (μ.prod ν) :=
    .of_bound d.kernel.aestronglyMeasurable 16.9 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.range x).1]; exact (d.range x).2)
  have m : Measurable (survive u v t) :=
    ((d.du t ht).1.comp measurable_fst).mul ((d.dv t ht).1.comp measurable_snd)
  have w := i.mul_bdd m.log.aestronglyMeasurable (c := -Real.log 0.17)
    (ae_of_all _ fun z => by
      have p := survive_bounds d ht z
      rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos (by linarith [p.1]) p.2)]
      exact neg_le_neg (Real.log_le_log (by norm_num) p.1))
  have j := (selected_bound (μ:=μ) (ν:=ν) d.kernel (C:=16.9) (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (d.range z).1]; exact (d.range z).2)).1
  rw [effective_initial d,div_le_iff₀ (by linarith [d.average.1] : 0 < ∫ z, k z ∂μ.prod ν)] at hg
  refine le_trans ?_ (integral_mono (j.const_mul (-(t*(q/2)))) w ?_)
  · rw [integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left hg ht.1]
  · intro z
    have e := survive_log d (left_mem_Icc.mpr d.duration.1) ht z
    rw [show survive u v 0 z = 1 by simp [survive,d.init₁,d.init₂],Real.log_one] at e
    simp only [hazard,marginal,d.init₁,d.init₂,mul_one,Prod.swap_prod_mk] at e
    unfold selected
    convert mul_le_mul_of_nonneg_left e (d.range z).1 using 1
    ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
