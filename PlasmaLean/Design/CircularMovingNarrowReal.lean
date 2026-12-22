/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNarrow

/-! # Real metric estimates for frequencies near a marked seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {W : Set ℝ} {g : ℝ → MetricData} {J : ℝ → Label} {s x β : ℝ}

private theorem stable_lower {F : ℝ → Angular} (h : SweepLip W (Newton.strip s) F)
    (ps : 0 < s) (hx : x ∈ W)
    (hol : ∀ z ∈ Newton.strip s, DifferentiableAt ℂ (F x) z)
    (per : ∀ a b : ℂ, F x (a+2*π,b) = F x (a,b) ∧ F x (a,b+2*π) = F x (a,b))
    (pos : ∀ p, 0 < (F x (embedPoint p)).re) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ y ∈ W ∩ ball x ε, ∀ p, δ ≤ (F y (embedPoint p)).re := by
  obtain ⟨M,pm,bd,lip⟩ := h
  have sf : StripFunction s M (F x) :=
    ⟨hol,bd x hx,fun a b => (per a b).1,fun a b => (per a b).2⟩
  let f := fun p => (F x (embedPoint p)).re
  have cf : Continuous f := Complex.continuous_re.comp (sf.trace ps)
  obtain ⟨N,pn,inv⟩ := periodic_scalar_bound (cf.inv₀ (fun p => (pos p).ne'))
    (fun a b => by simp [f,embedPoint,sf.pa]) (fun a b => by simp [f,embedPoint,sf.pu])
  have low (p) : N⁻¹ ≤ f p :=
    (inv_le_comm₀ pn (pos p)).mpr ((le_abs_self _).trans (inv p))
  refine ⟨N⁻¹/2,N⁻¹/2/(M+1),by positivity,by positivity,?_⟩
  rintro y ⟨hy,near⟩ p
  rw [mem_ball,Real.dist_eq,lt_div_iff₀ (by positivity)] at near
  have est := (Complex.abs_re_le_norm _).trans
    (lip y hy x hx (embedPoint p) (by simp [Newton.strip,embedPoint,ps]))
  rw [Complex.sub_re] at est
  have k : N⁻¹ ≤ (F x (embedPoint p)).re := low p
  linarith [(abs_le.mp est).1,abs_nonneg (y-x)]

private theorem stable_trace {F : ℝ → Angular} {R : ℝ → Label}
    (h : SweepLip W (Newton.strip s) F) (ps : 0 < s)
    (hol : ∀ y ∈ W, ∀ z ∈ Newton.strip s, AnalyticAt ℂ (F y) z)
    (eq : ∀ y ∈ W, ∀ p, F y (embedPoint p) = (R y p : ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ W, Continuous (R y) ∧ ∀ p, |R y p| ≤ M := by
  obtain ⟨M,pm,bd,_⟩ := h
  have he (p) : embedPoint p ∈ Newton.strip s := by simp [Newton.strip,embedPoint,ps]
  refine ⟨M,pm,?_⟩
  intro y hy
  constructor
  · have e : R y = fun p => (F y (embedPoint p)).re := funext fun p => by rw [eq y hy,Complex.ofReal_re]
    rw [e]
    exact continuous_iff_continuousAt.mpr fun p => Complex.continuous_re.continuousAt.comp
      ((hol y hy _ (he p)).continuousAt.comp (show ContinuousAt embedPoint p by
        unfold embedPoint; fun_prop))
  intro p
  have k := bd y hy _ (he p)
  simpa [eq y hy] using k


theorem PeriodicData.real_near {K Y : Map3} (h : PeriodicData W g J s) (ps : 0 < s)
    (hx : x ∈ W) (seed : MarkedSeed K Y x β) (eg : g x = induced K Y) (ej : J x = seed.F) :
    ∃ δ B ε : ℝ, 0 < δ ∧ 0 < B ∧ 0 < ε ∧
      ∀ y ∈ W ∩ ball x ε, (g y).RealBounds (J y) δ B := by
  let f := periodicMetric ∘ g
  let P := periodicComponent J (1,0)
  let D := fun y z => (f y).det z
  let L := fun y z => (f y).disc 0 z (P y z)
  have ex (y) (hy : y ∈ W) : (f y).Extends (g y) := (h.2.2.2 y hy).1
  have an (y) (hy : y ∈ W) (z) (hz : z ∈ Newton.strip s) := (h.2.2.2 y hy).2.2.2.2 z hz
  have ep (y) (hy : y ∈ W) (p) :
      P y (embedPoint p) = (fderiv ℝ (J y) p (1,0) : ℂ) := (h.2.2.2 y hy).2.2.1.first p
  have ed (y) (hy : y ∈ W) (p) : D y (embedPoint p) = ((g y).det p : ℂ) := by
    obtain ⟨a,b,c,_⟩ := ex y hy p
    simp [D,ComplexMetric.det,a,b,c,MetricData.det]
  have el (y) (hy : y ∈ W) (p) : L y (embedPoint p) =
      ((g y).disc 0 p (fderiv ℝ (J y) p (1,0)) : ℂ) := by
    obtain ⟨a,b,c,e⟩ := ex y hy p
    simp [L,ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det,a,b,c,e,ep y hy,
      MetricData.disc,MetricData.level,MetricData.det]
  obtain ⟨la,lb,lc,le⟩ := h.1
  have ld : SweepLip W (Newton.strip s) D := by
    simpa only [D,f,ComplexMetric.det,pow_two,sub_eq_add_neg] using
      (la.mul lc).add (lb.mul lb).neg
  have ll : SweepLip W (Newton.strip s) L := by
    simpa only [L,f,P,D,ComplexMetric.disc,ComplexMetric.level,mul_zero,add_zero,
      pow_two,sub_eq_add_neg] using (lc.mul le).add (ld.mul (h.2.1.mul h.2.1)).neg
  have ad (y) (hy : y ∈ W) (z) (hz : z ∈ Newton.strip s) : AnalyticAt ℂ (D y) z := by
    obtain ⟨a,b,c,_⟩ := (an y hy z hz).1
    exact (a.mul c).sub (b.pow 2)
  obtain ⟨_,_,ca⟩ := stable_trace (R := fun y => (g y).a) la ps
    (fun y hy z hz => (an y hy z hz).1.1) (fun y hy p => (ex y hy p).1)
  obtain ⟨_,_,cb⟩ := stable_trace (R := fun y => (g y).b) lb ps
    (fun y hy z hz => (an y hy z hz).1.2.1) (fun y hy p => (ex y hy p).2.1)
  obtain ⟨C,pc,cc⟩ := stable_trace (R := fun y => (g y).c) lc ps
    (fun y hy z hz => (an y hy z hz).1.2.2.1) (fun y hy p => (ex y hy p).2.2.1)
  obtain ⟨E,pe,ce⟩ := stable_trace (R := fun y => (g y).e) le ps
    (fun y hy z hz => (an y hy z hz).1.2.2.2) (fun y hy p => (ex y hy p).2.2.2)
  obtain ⟨A,pa,cd⟩ := stable_trace (R := fun y => (g y).det) ld ps ad ed
  obtain ⟨M,pm,cm⟩ := stable_trace (R := fun y p => fderiv ℝ (J y) p (1,0)) h.2.1 ps
    (fun y hy z hz => (an y hy z hz).2.1) ep
  have per := (h.2.2.2 x hx).2.1.per
  have pd (a b : ℂ) : D x (a+2*π,b) = D x (a,b) ∧ D x (a,b+2*π) = D x (a,b) := by
    obtain ⟨u,v⟩ := per (f x).a (Or.inl rfl) a b
    obtain ⟨w,t⟩ := per (f x).b (Or.inr (Or.inl rfl)) a b
    obtain ⟨i,j⟩ := per (f x).c (Or.inr (Or.inr (Or.inl rfl))) a b
    simp [D,ComplexMetric.det,u,v,w,t,i,j]
  obtain ⟨c,u,hc,hu,bc⟩ := stable_lower (F := fun y => (f y).c) lc ps hx
    (fun z hz => (an x hx z hz).1.2.2.1.differentiableAt)
    (per _ (Or.inr (Or.inr (Or.inl rfl)))) (fun p => by
      rw [(ex x hx p).2.2.1,Complex.ofReal_re,eg]; exact (induced_pos seed.imm).1 p)
  obtain ⟨d,v,hd,hv,bd⟩ := stable_lower ld ps hx (fun z hz => (ad x hx z hz).differentiableAt)
    pd (fun p => by rw [ed x hx,Complex.ofReal_re,eg]; exact (induced_pos seed.imm).2 p)
  obtain ⟨_,_,_,_,sf⟩ := h.strip_discriminant
  have sl := (sf x hx).2
  obtain ⟨l,w,hl,hw,bl⟩ := stable_lower ll ps hx sl.hol
    (fun a b => ⟨sl.pa a b,sl.pu a b⟩) (fun p => by
      rw [el x hx,Complex.ofReal_re,eg,ej,marked_discriminant seed]
      exact sq_pos_of_pos (AffineSurface.flow seed p).1)
  let δ := min d (min 1 l)
  have pos : 0 < δ := by unfold δ; positivity
  have sq : δ^2 ≤ l := by
    have hδ : δ ≤ min 1 l := min_le_right _ _
    nlinarith [(le_min_iff.mp hδ).1,(le_min_iff.mp hδ).2]
  refine ⟨δ,C+E+A+M+1,min u (min v w),pos,by positivity,by positivity,?_⟩
  rintro y ⟨hy,m⟩
  rw [mem_ball,lt_min_iff,lt_min_iff] at m
  refine ⟨(ca y hy).1,(cb y hy).1,(cc y hy).1,(ce y hy).1,?_,?_,?_,?_,?_,?_⟩
  · intro p
    have b := bc y ⟨hy,m.1⟩ p
    rw [(ex y hy p).2.2.1,Complex.ofReal_re] at b
    exact hc.trans_le b
  · intro p
    linarith [(cc y hy).2 p,le_abs_self ((g y).c p)]
  · intro p
    linarith [(ce y hy).2 p,le_abs_self ((g y).e p)]
  · intro p
    have b := bd y ⟨hy,m.2.1⟩ p
    rw [ed y hy,Complex.ofReal_re] at b
    exact ⟨(min_le_left _ _).trans b,by linarith [(cd y hy).2 p,le_abs_self ((g y).det p)]⟩
  · intro p
    linarith [(cm y hy).2 p]
  intro p
  have b := bl y ⟨hy,m.2.2⟩ p
  rw [el y hy,Complex.ofReal_re] at b
  exact sq.trans b

end PlasmaLean.Circular.Construction.Flow.Persist
