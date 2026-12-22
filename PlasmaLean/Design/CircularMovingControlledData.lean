/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAchieved
public import PlasmaLean.Design.CircularMovingNarrow

/-! # Uniform off-graph sample bounds for periodic sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton


open MetricSheet

variable {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {s δ B C : ℝ}

def CoeffControl (W : Set ℝ) (s C : ℝ) (F : ℝ → Angular) :=
  (∀ y ∈ W, ∀ z ∈ Newton.strip s, ‖F y z‖ ≤ C) ∧
  ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ Newton.strip s, ‖F x z - F y z‖ ≤ C * |x-y|

def ControlledData (W : Set ℝ) (g : ℝ → MetricData) (J : ℝ → Label) (s C : ℝ) :=
  PeriodicData W g J s ∧
  CoeffControl W s C (fun y => (periodicMetric (g y)).a) ∧
  CoeffControl W s C (fun y => (periodicMetric (g y)).b) ∧
  CoeffControl W s C (fun y => (periodicMetric (g y)).c) ∧
  CoeffControl W s C (fun y => (periodicMetric (g y)).e) ∧
  CoeffControl W s C (periodicComponent J (1,0)) ∧
  CoeffControl W s C (periodicComponent J (0,1))

theorem ControlledData.discriminant (h : ControlledData W g J s C) :
    ∀ y ∈ W, let f := periodicMetric (g y)
    StripFunction s C f.c ∧
    StripFunction s (C*C+(C*C+C*C)*(C*C)) (fun z => f.disc 0 z (periodicComponent J (1,0) y z)) := by
  obtain ⟨h,⟨ba,_⟩,⟨bb,_⟩,⟨bc,_⟩,⟨be,_⟩,⟨bp,_⟩,_⟩ := h
  intro y hy f
  obtain ⟨_,per,_,pt,an⟩ := h.2.2.2 y hy
  have k (H : Angular) (m : H ∈ ({f.a,f.b,f.c,f.e} : Set Angular)) (M : ℝ)
      (hol : ∀ z ∈ Newton.strip s, AnalyticAt ℂ H z)
      (bd : ∀ z ∈ Newton.strip s, ‖H z‖ ≤ M) : StripFunction s M H :=
    ⟨fun z hz => (hol z hz).differentiableAt,bd,
      fun x u => (per.per H m x u).1,fun x u => (per.per H m x u).2⟩
  have a := k f.a (by simp) C (fun z hz => (an z hz).1.1) (ba y hy)
  have b := k f.b (by simp) C (fun z hz => (an z hz).1.2.1) (bb y hy)
  have c := k f.c (by simp) C (fun z hz => (an z hz).1.2.2.1) (bc y hy)
  have e := k f.e (by simp) C (fun z hz => (an z hz).1.2.2.2) (be y hy)
  have p : StripFunction s C (periodicComponent J (1,0) y) :=
    ⟨fun z hz => (an z hz).2.1.differentiableAt,bp y hy,
      fun x u => (pt _ (Or.inl rfl) x u).1,fun x u => (pt _ (Or.inl rfl) x u).2⟩
  refine ⟨c,?_⟩
  simpa only [ComplexMetric.disc,ComplexMetric.det,ComplexMetric.level,mul_zero,add_zero,
    pow_two,sub_eq_add_neg] using
    (c.times e).plus ((((a.times c).plus (b.times b).negative).times (p.times p)).negative)

theorem controlled_narrow (ps : 0 < s) (pd : 0 < δ) (pb : 0 < B) (pc : 0 ≤ C) :
    ∃ r μ : ℝ, 0 < r ∧ r ≤ s ∧ 0 < μ ∧
      ∀ {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label}, ControlledData W g J s C →
      (∀ y ∈ W, (g y).RealBounds (J y) δ B) → ∀ y ∈ W, ∀ z ∈ Newton.strip r,
      let f := periodicMetric (g y)
      let p := periodicComponent J (1,0) y z
      μ ≤ ‖f.c z‖ ∧ μ ≤ (f.c z).re ∧ ∀ t : ℝ, 0 ≤ t → μ ≤ (f.disc t z p).re := by
  have pD : 0 ≤ C*C+(C*C+C*C)*(C*C) := by positivity
  obtain ⟨u,pu,us,cu⟩ := StripFunction.positive_width ps (by positivity : 0 < δ^2/B) pc
  obtain ⟨v,pv,_,dv⟩ := StripFunction.positive_width ps (by positivity : 0 < δ^2) pD
  let μ := min (δ^2/B/2) (δ^2/2)
  refine ⟨min u v,μ,lt_min pu pv,(min_le_left _ _).trans us,by unfold μ; positivity,?_⟩
  intro W g J h bd y hy z hz f p
  have reg := h.discriminant
  obtain ⟨ext,_,lift,_,_⟩ := h.1.2.2.2 y hy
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
