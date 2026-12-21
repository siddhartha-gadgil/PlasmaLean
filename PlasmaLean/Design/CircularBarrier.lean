/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMaximum

/-! # A quadratic barrier and a finite-return budget for the selected action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control Metric
open scoped Topology

def radiusSq (z : Plane) : ℝ := z.1^2+z.2^2

private theorem radius_bounds (z : Plane) :
    ‖z‖^2 ≤ radiusSq z ∧ radiusSq z ≤ 2*‖z‖^2 := by
  simp only [radiusSq,Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h,sq_abs]
    constructor <;> nlinarith [sq_nonneg z.1,sq_abs z.1,sq_abs z.2,abs_nonneg z.1]
  · rw [max_eq_left h,sq_abs]
    constructor <;> nlinarith [sq_nonneg z.2,sq_abs z.1,sq_abs z.2,abs_nonneg z.2]

private theorem bound_of_limit (J : Plane → ℝ) (hj : J 0 = 0)
    (h : ∀ (Z : ℝ → Plane) (v : Plane), Tendsto Z (𝓝[≠] 0) (𝓝 v) →
      Tendsto (fun e => J (e • Z e) / e^2) (𝓝[≠] 0) (𝓝 (radiusSq v))) :
    ∀ᶠ z in 𝓝 (0:Plane), ‖z‖^2/2 ≤ J z ∧ J z ≤ 3*‖z‖^2 := by
  let A := fun z : Plane => |J z - radiusSq z| - radiusSq z/2
  have a0 : A 0 = 0 := by simp [A,hj,radiusSq]
  have peak : ∀ᶠ z in 𝓝[≠] (0:Plane), A z < A 0 := by
    apply strict_max
    intro Z v hv hz
    have cv : Continuous radiusSq := by unfold radiusSq; fun_prop
    have t := cv.continuousAt.tendsto.comp hz
    have q := ((h Z v hz).sub t).abs
    have pos : 0 < radiusSq v := by linarith [(radius_bounds v).1,show ‖v‖^2 = 1 by rw [hv]; norm_num]
    have neg : |radiusSq v - radiusSq v| - radiusSq v/2 < 0 := by simp; linarith
    filter_upwards [(q.sub (t.div_const 2)).eventually (gt_mem_nhds neg),self_mem_nhdsWithin]
      with e he hn
    have eq : radiusSq (e • Z e) = e^2*radiusSq (Z e) := by simp [radiusSq]; ring
    have ep := sq_pos_of_ne_zero (show e ≠ 0 from hn)
    rw [a0]
    suffices A (e • Z e)/e^2 < 0 by simpa using (div_lt_iff₀ ep).mp this
    convert he using 1
    change (|J (e • Z e) - radiusSq (e • Z e)| - radiusSq (e • Z e)/2)/e^2 =
      |J (e • Z e)/e^2 - radiusSq (Z e)| - radiusSq (Z e)/2
    rw [eq,sub_div,show |J (e • Z e)-e^2*radiusSq (Z e)|/e^2 =
      |(J (e • Z e)-e^2*radiusSq (Z e))/e^2| by rw [abs_div,abs_of_pos ep],
      sub_div,mul_div_cancel_left₀ _ ep.ne']
    have nz : e ≠ 0 := hn
    field_simp
  filter_upwards [eventually_nhdsWithin_iff.mp peak] with z hz
  by_cases hn : z = 0
  · simp [hn,hj]
  have ha := hz hn
  rw [a0] at ha
  obtain ⟨u,v⟩ := abs_lt.mp (sub_neg.mp ha)
  obtain ⟨l,r⟩ := radius_bounds z
  constructor <;> linarith

variable {p : Poly}

def Flow.loss (f : Flow p π) (θ s : ℝ) (z : Plane) :=
  f.labelAction θ 0 - f.labelAction θ (Control.launch s z.1 z.2)

theorem Flow.barrier (f : Flow p π) (θ s : ℝ) (h : f.StableLimit θ)
    (d : ∀ x y : ℝ, let u := Control.launch s x y
      Tendsto (fun e => (f.action θ u.1 u.2 e - f.action θ u.1 u.2 0)/e^2)
        (𝓝[≠] 0) (𝓝 (-(x^2+y^2)))) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0:Plane) r,
      ‖z‖^2/2 ≤ f.loss θ s z ∧ f.loss θ s z ≤ 3*‖z‖^2 := by
  suffices ∀ᶠ z in 𝓝 (0:Plane), ‖z‖^2/2 ≤ f.loss θ s z ∧ f.loss θ s z ≤ 3*‖z‖^2 by
    obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp this
    exact ⟨r,hr,fun z hz => b hz⟩
  apply bound_of_limit _ (by simp [loss,Control.launch]; exact sub_self _)
  intro Z v hz
  let T := fun z : Plane => Control.launch s z.1 z.2
  have ct : Continuous T := by unfold T Control.launch; fun_prop
  have lim := (h (T ∘ Z) (T v) (ct.continuousAt.tendsto.comp hz) _ (d v.1 v.2)).neg
  rw [neg_neg] at lim
  apply lim.congr'
  filter_upwards with e
  have eq : T (e • Z e) = e • T (Z e) := by
    ext <;> simp [T,Control.launch] <;> ring
  change -((f.action θ (T (Z e)).1 (T (Z e)).2 e - f.action θ (T v).1 (T v).2 0)/e^2) =
    (f.labelAction θ 0 - f.labelAction θ (T (e • Z e)))/e^2
  rw [eq,f.labelAction_smul,← zero_smul ℝ (T v),f.labelAction_smul]
  ring

/-- A first-exit estimate for the actual action deficit. It applies to
any return map satisfying the two stated local bounds. -/
theorem Flow.budget (f : Flow p π) {θ s r : ℝ} (hr : 0 < r)
    (bounds : ∀ z ∈ ball (0:Plane) r,
      ‖z‖^2/2 ≤ f.loss θ s z ∧ f.loss θ s z ≤ 3*‖z‖^2)
    {F : Plane → Plane} {δ : ℝ} (hd : 0 ≤ δ)
    (step : ∀ z : Plane, ‖z‖ < r/2 → ‖F z-z‖ ≤ r/2 ∧
      f.loss θ s (F z) - f.loss θ s z ≤ δ)
    {N : ℕ} (budget : N*δ ≤ r^2/16)
    {z : Plane} (start : ‖z‖ ≤ r/8) :
    ∀ n ≤ N, ‖F^[n] z‖ < r/2 ∧ f.loss θ s (F^[n] z) ≤ 3*r^2/64 + n*δ := by
  intro n hn
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,add_zero]
    have h : z ∈ ball (0:Plane) r := by rw [mem_ball,dist_zero_right]; linarith
    exact ⟨by linarith,(bounds z h).2.trans (by nlinarith [norm_nonneg z])⟩
  | succ n ih =>
    obtain ⟨inside,old⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨short,change⟩ := step _ inside
    have mem : F (F^[n] z) ∈ ball (0:Plane) r := by
      rw [mem_ball,dist_zero_right]
      apply (norm_le_norm_sub_add _ (F^[n] z)).trans_lt
      linarith
    rw [Function.iterate_succ_apply']
    have loss : f.loss θ s (F (F^[n] z)) ≤ 3*r^2/64 + ↑(n+1:ℕ)*δ := by
      rw [Nat.cast_succ]
      linarith
    have lim := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hd).trans budget
    exact ⟨by nlinarith [(bounds _ mem).1],loss⟩

/-- Existence of an actual vacuum field and a two-sided local action
barrier in the coordinates in which the quadratic term was selected. -/
theorem action_barrier :
    ∃ (q : Poly) (θ s : ℝ), IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
    θ ∈ Ioo 0 π ∧ s ∈ Ioo (-θ) θ ∧ Function.Bijective (fun z : Plane => Control.launch s z.1 z.2) ∧
    ∃ (f : Flow q π) (r : ℝ), 0 < r ∧ ∀ z ∈ ball (0:Plane) r,
      let u := Control.launch s z.1 z.2
      (‖z‖^2/2 ≤ f.loss θ s z ∧ f.loss θ s z ≤ 3*‖z‖^2) ∧
      ∃ l r', f.Mirrors θ u.1 u.2 1 l r' ∧
        f.labelAction θ u = ∫ t in l..r', f.length u.1 u.2 1 t * √(2-cos θ-f.strength u.1 u.2 1 t) := by
  obtain ⟨θ,ht,s,hs,hz,bij,sel⟩ := negative_action
  obtain ⟨b,hh,hp⟩ := Seed.seed
  obtain ⟨a,k,c,ih,iq,hv,_,_,_,f,h⟩ := sel b hh hp (fun _ => 0) (fun _ _ => 0)
  obtain ⟨r,hr,bounds⟩ := f.barrier θ s (f.stable ih iq ht hz) (fun x y => (h x y).2.1)
  let T := fun z : Plane => Control.launch s z.1 z.2
  have ct : Continuous T := by unfold T Control.launch; fun_prop
  have t0 : T 0 = 0 := by ext <;> simp [T,Control.launch]
  have near := ct.tendsto 0
  rw [t0] at near
  obtain ⟨d,hd,m⟩ := Metric.mem_nhds_iff.mp (near.eventually (f.launch_mirrors ih iq ht))
  refine ⟨_,θ,s,ih,iq,hv,ht,hs,bij,f,min r d,lt_min hr hd,?_⟩
  intro z hmem
  exact ⟨bounds z (ball_subset_ball (min_le_left r d) hmem),
    m (ball_subset_ball (min_le_right r d) hmem)⟩

end PlasmaLean.Circular.Construction
