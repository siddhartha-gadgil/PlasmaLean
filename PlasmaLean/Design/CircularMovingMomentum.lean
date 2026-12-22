/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricMatch

/-! # Lower bound on the relative momentum from the first column -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

theorem Budget.Corrections.column_tail {d : Budget} {f : ℕ → Label} {W : Label}
    (h : d.Corrections f) (lim : Converges f W) (z : ℝ × ℝ) :
    |fderiv ℝ (f 1) z (1,0) - fderiv ℝ W z (1,0)| ≤ d.tailFactor*(d.e 0)^2 := by
  have step (n) : dist (fderiv ℝ (f n) z (1,0)) (fderiv ℝ (f (n+1)) z (1,0)) ≤ d.cost n := by
    have bd := h.step n z
    rw [dist_eq_norm] at bd ⊢
    simpa [Prod.norm_def] using ContinuousLinearMap.le_of_opNorm_le _ bd (1,0)
  rw [← Real.dist_eq]
  exact (dist_le_tsum_of_dist_le_of_tendsto _ step d.summable (lim.slope z (1,0)) 1).trans
    d.quadratic_tail

theorem Setup.Sequence.momentum_graph {q : Plan} {u : Setup q} {freq : ℝ}
    {w : Allowed q freq} {G : ℕ → Lift} (h : u.Sequence w G)
    {H V : Ham} {m M t E : ℝ} {U : Domain H V m M}
    (seed : u.seed = flatLift) (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U)
    {b : ℂ} (lim : Tendsto (fun i => (G i t).b) atTop (𝓝 b))
    (first : ∀ z, |fderiv ℝ (slice (G 1 t).W) z (1,0) - (G 1 t).b.re| ≤ E)
    (small : 2*(E + 2*q.run.budget.tailFactor*q.e^2) ≤ |b.re|) :
    ∃ g : TiltGraph H V (1/2) 2 freq b.re, (∀ z, (z,g.mom z) ∈ U.S) ∧
      AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
      ∀ z, |b.re|/3 ≤ |g.mom z| := by
  have init : slice (u.seed t).X = Prod.fst := by rw [seed]; funext z; exact Complex.ofReal_re z.1
  let o := h.realOrbit init ht comp
  obtain ⟨X,cx,_⟩ := o.cx.limit
  obtain ⟨W,cw,_⟩ := o.cw.limit
  obtain ⟨g,ins,ex,ew⟩ := o.specified_labels cx.point cw.point
    (Complex.continuous_re.continuousAt.tendsto.comp lim)
  obtain ⟨x,y⟩ := h.analytic strip_analytic ht
  have ax' : AnalyticOnNhd ℝ g.X univ := by rw [ex]; exact x _ cx.point
  have aw' : AnalyticOnNhd ℝ g.W univ := by rw [ew]; exact y _ cw.point
  obtain ⟨A,ca,xa,ax⟩ := label_inverse g.cx g.small
  have an := analytic_label_inverse ax' ca xa ax
  refine ⟨g.graph A ca xa ax,?_,?_,an,?_⟩
  · intro z
    rw [g.graph_mom]
    have hz := ins (A z,z.2)
    unfold state at hz
    rw [xa,Prod.mk.eta] at hz
    exact hz
  · intro z _
    exact (aw' (A z,z.2) (mem_univ _)).comp (f := fun w => (A w,w.2)) ((an z (mem_univ _)).prod analyticAt_snd)
  intro z
  rw [g.graph_mom,LabelGraph.P,ew,abs_div]
  let v := (A z,z.2)
  have lb := g.bounds v
  have pos : 0 < fderiv ℝ g.X v (1,0) := lt_of_lt_of_le (by norm_num) lb.1
  rw [abs_of_pos pos,le_div_iff₀ pos]
  have tail := o.cw.column_tail cw v
  rw [q.run.initial] at tail
  have e := h.period_tail (b := 0) (by rw [seed]; exact fun _ _ => rfl) ht lim
  have r := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re] at r
  have l := first v
  change |fderiv ℝ (slice (G 1 t).W) v (1,0) - fderiv ℝ W v (1,0)| ≤ _ at tail
  have mid : |b.re|/2 ≤ |fderiv ℝ W v (1,0)| := by
    rw [abs_le] at r l tail
    rcases le_total 0 b.re with p|p
    · rw [abs_of_nonneg p] at small ⊢
      linarith [le_abs_self (fderiv ℝ W v (1,0))]
    rw [abs_of_nonpos p] at small ⊢
    linarith [neg_le_abs (fderiv ℝ W v (1,0))]
  exact (mul_le_mul_of_nonneg_left lb.2 (by positivity : 0 ≤ |b.re|/3)).trans (by linarith)

end PlasmaLean.Circular.CoilControl.Newton
