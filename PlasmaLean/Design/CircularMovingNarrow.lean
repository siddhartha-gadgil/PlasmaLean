/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPeriodicData

/-! # Cauchy control from the real trace to a thinner strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Metric Set

namespace StripFunction

variable {f : Angular} {s A r : ℝ}

theorem toward_real (h : StripFunction s A f) (ps : 0 < s)
    (le : r ≤ s/4) {z : Angles} (hz : z ∈ strip r) :
    ‖f z - f (embedPoint (z.1.re,z.2.re))‖ ≤ A/(s/2)*r := by
  let c := embedPoint (z.1.re,z.2.re)
  have rad (w : ℂ) : ‖w - (w.re:ℂ)‖ = |w.im| := by
    rw [show w - (w.re:ℂ) = (w.im:ℂ)*Complex.I by
      rw [sub_eq_iff_eq_add,add_comm,Complex.re_add_im],norm_mul]
    simp
  have hc : ‖z-c‖ ≤ r := by
    rw [Prod.norm_def]
    exact max_le ((rad _).le.trans hz.1.le) ((rad _).le.trans hz.2.le)
  have sub : closedBall c (s/4) ⊆ strip (s-s/2) := by
    intro w hw
    have center : c ∈ strip (s-s/2-s/4) := by
      simp [strip,c,embedPoint,show 0 < s-s/2-s/4 by linarith]
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_add center hw
  have nn : 0 ≤ A := (norm_nonneg _).trans (h.bound c (by simp [strip,c,embedPoint,ps]))
  have inside : z ∈ closedBall c (s/4) := by rw [mem_closedBall,dist_eq_norm]; exact hc.trans le
  have lip := (convex_closedBall c (s/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (h.restrict (show s-s/2 ≤ s by linarith)).hol w (sub hw))
    (fun w hw => cauchy_strip nn (half_pos ps) h w (sub hw))
    (mem_closedBall_self (by positivity)) inside
  exact lip.trans (mul_le_mul_of_nonneg_left hc (by positivity))

theorem positive_width {m : ℝ} (ps : 0 < s) (pm : 0 < m) (pa : 0 ≤ A) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∀ f : Angular, StripFunction s A f →
      (∀ z, m ≤ (f (embedPoint z)).re) → ∀ z ∈ strip r, m/2 ≤ (f z).re := by
  let r := min (s/4) (m/2/(A/(s/2)+1))
  have pr : 0 < r := by unfold r; positivity
  have le : r ≤ s/4 := min_le_left _ _
  have small := (le_div_iff₀ (by positivity : 0 < A/(s/2)+1)).mp
    (show r ≤ m/2/(A/(s/2)+1) from min_le_right _ _)
  refine ⟨r,pr,by linarith,?_⟩
  intro f h lo z hz
  have b := (Complex.abs_re_le_norm _).trans (h.toward_real ps le hz)
  rw [Complex.sub_re] at b
  linarith [(abs_le.mp b).1,lo (z.1.re,z.2.re)]

end StripFunction

end PlasmaLean.Circular.CoilControl.Newton

namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real PolynomialField Vacuum Design.RationalStellarator
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {s δ B : ℝ}

theorem PeriodicData.strip_discriminant (h : PeriodicData W g J s) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ y ∈ W,
      let f := periodicMetric (g y)
      StripFunction s C f.c ∧
      StripFunction s D (fun z => f.disc 0 z (periodicComponent J (1,0) y z)) := by
  obtain ⟨⟨⟨A,pa,ba,_⟩,⟨B,pb,bb,_⟩,⟨C,pc,bc,_⟩,⟨E,pe,be,_⟩⟩,⟨P,pp,bp,_⟩,_,data⟩ := h
  refine ⟨C,C*E+(A*C+B*B)*(P*P),pc,by positivity,?_⟩
  intro y hy f
  obtain ⟨_,per,_,pt,an⟩ := data y hy
  have k (H : Angular) (m : H ∈ ({f.a,f.b,f.c,f.e} : Set Angular)) (M : ℝ)
      (hol : ∀ z ∈ Newton.strip s, AnalyticAt ℂ H z)
      (bd : ∀ z ∈ Newton.strip s, ‖H z‖ ≤ M) : StripFunction s M H :=
    ⟨fun z hz => (hol z hz).differentiableAt,bd,
      fun x u => (per.per H m x u).1,fun x u => (per.per H m x u).2⟩
  have a := k f.a (by simp) A (fun z hz => (an z hz).1.1) (ba y hy)
  have b := k f.b (by simp) B (fun z hz => (an z hz).1.2.1) (bb y hy)
  have c := k f.c (by simp) C (fun z hz => (an z hz).1.2.2.1) (bc y hy)
  have e := k f.e (by simp) E (fun z hz => (an z hz).1.2.2.2) (be y hy)
  have p : StripFunction s P (periodicComponent J (1,0) y) :=
    ⟨fun z hz => (an z hz).2.1.differentiableAt,bp y hy,
      fun x u => (pt _ (Or.inl rfl) x u).1,fun x u => (pt _ (Or.inl rfl) x u).2⟩
  refine ⟨c,?_⟩
  simpa only [ComplexMetric.disc,ComplexMetric.det,ComplexMetric.level,mul_zero,add_zero,
    pow_two,sub_eq_add_neg] using
    (c.times e).plus ((((a.times c).plus (b.times b).negative).times (p.times p)).negative)

theorem PeriodicData.narrow (h : PeriodicData W g J s) (ps : 0 < s) (pd : 0 < δ) (pb : 0 < B)
    (bd : ∀ y ∈ W, (g y).RealBounds (J y) δ B) :
    ∃ r μ : ℝ, 0 < r ∧ r ≤ s ∧ 0 < μ ∧ ∀ y ∈ W, ∀ z ∈ Newton.strip r,
      let f := periodicMetric (g y)
      let p := periodicComponent J (1,0) y z
      μ ≤ ‖f.c z‖ ∧ μ ≤ (f.c z).re ∧ ∀ t : ℝ, 0 ≤ t → μ ≤ (f.disc t z p).re := by
  obtain ⟨C,D,pc,pD,reg⟩ := h.strip_discriminant
  obtain ⟨u,pu,us,cu⟩ := StripFunction.positive_width ps (by positivity : 0 < δ^2/B) pc
  obtain ⟨v,pv,_,dv⟩ := StripFunction.positive_width ps (by positivity : 0 < δ^2) pD
  let μ := min (δ^2/B/2) (δ^2/2)
  refine ⟨min u v,μ,lt_min pu pv,(min_le_left _ _).trans us,by unfold μ; positivity,?_⟩
  intro y hy z hz f p
  obtain ⟨ext,_,lift,_,_⟩ := h.2.2.2 y hy
  have real (q : ℝ × ℝ) : δ^2 ≤ (g y).c q * (g y).e q := by
    have m := (bd y hy).margin q
    simp only [MetricData.disc,MetricData.level,mul_zero,add_zero] at m
    exact m.trans (sub_le_self _ (mul_nonneg (pd.le.trans ((bd y hy).determinant q).1)
      (sq_nonneg _)))
  have c (q : ℝ × ℝ) : δ^2/B ≤ (f.c (embedPoint q)).re := by
    change δ^2/B ≤ (((periodicMetric ∘ g) y).c (embedPoint q)).re
    rw [(ext q).2.2.1,Complex.ofReal_re,div_le_iff₀ pb]
    exact (real q).trans (mul_le_mul_of_nonneg_left ((bd y hy).energy q) ((bd y hy).pos q).le)
  have d (q : ℝ × ℝ) :
      δ^2 ≤ (f.disc 0 (embedPoint q) (periodicComponent J (1,0) y (embedPoint q))).re := by
    have eq : f.disc 0 (embedPoint q) (periodicComponent J (1,0) y (embedPoint q)) =
        ((g y).disc 0 q (fderiv ℝ (J y) q (1,0)) : ℂ) := by
      obtain ⟨a,b,c,e⟩ := ext q
      simp only [Function.comp_apply] at a b c e
      simp [f,ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det,MetricData.disc,
        MetricData.level,MetricData.det,a,b,c,e,lift.first]
    rw [eq,Complex.ofReal_re]
    exact (bd y hy).margin q
  have lc : μ ≤ (f.c z).re := (min_le_left _ _).trans
    (cu _ (reg y hy).1 c z ⟨hz.1.trans_le (min_le_left _ _),hz.2.trans_le (min_le_left _ _)⟩)
  have ld : μ ≤ (f.disc 0 z p).re := (min_le_right _ _).trans
    (dv _ (reg y hy).2 d z ⟨hz.1.trans_le (min_le_right _ _),hz.2.trans_le (min_le_right _ _)⟩)
  refine ⟨lc.trans (Complex.re_le_norm _),lc,?_⟩
  intro t ht
  rw [show f.disc t z p = f.disc 0 z p + f.c z * (2*t) by
    unfold ComplexMetric.disc ComplexMetric.level; ring,Complex.add_re]
  exact ld.trans (le_add_of_nonneg_right (by
    have nn := (show 0 < μ by unfold μ; positivity).le.trans lc
    simpa using mul_nonneg nn (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)))

end PlasmaLean.Circular.Construction.Flow.Persist
