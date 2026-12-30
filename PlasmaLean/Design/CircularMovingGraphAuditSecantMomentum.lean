/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantLabel

/-! # The momentum differs quadratically from its meridional coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

theorem graph {q : Plan} {u : Setup q} {freq : ℝ}
    {w : Allowed q freq} {G : ℕ → Lift} (h : u.Sequence w G)
    {H V : Ham} {m M t E : ℝ} {U : Domain H V m M}
    (seed : u.seed = flatLift) (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible t U)
    {b : ℂ} (lim : Tendsto (fun i => (G i t).b) atTop (𝓝 b))
    (first : ∀ z, |fderiv ℝ (slice (G 1 t).W) z (1,0) - (G 1 t).b.re| ≤ E)
    {cap scale size : ℝ} (small : E + 2*q.run.budget.tailFactor*q.e^2 ≤ cap)
    (sz : |b.re| ≤ size) (bd : 2*q.run.budget.D*q.e ≤ scale) :
    ∃ g : TiltGraph H V (1/2) 2 freq b.re, (∀ z, (z,g.mom z) ∈ U.S) ∧
      AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧
      ∀ z, |g.mom z - b.re| ≤ 2*(cap + size*scale) := by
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
  rw [g.graph_mom,LabelGraph.P,ew,ex]
  let v := (A z,z.2)
  have lb := g.bounds v
  have tail := o.cw.column_tail cw v
  rw [q.run.initial] at tail
  have e := h.period_tail (b := 0) (by rw [seed]; exact fun _ _ => rfl) ht lim
  have r := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re] at r
  have l := first v
  change |fderiv ℝ (slice (G 1 t).W) v (1,0) - fderiv ℝ W v (1,0)| ≤ _ at tail

  have axc := column o.cx cx o.init v
  rw [q.run.initial] at axc
  rw [ex] at lb
  exact quotient lb.1 (by rw [abs_le] at tail l r ⊢; constructor <;> linarith)
    (axc.trans bd) sz

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
