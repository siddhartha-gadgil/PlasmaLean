/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorAngle

/-! # The full derivative error of the inverse angular label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

def total (d : Budget) := 2*d.D*d.e 0

theorem cost (d : Budget) : ∑' n, d.cost n ≤ total d := by
  have h := (newton_decay d.ha d.hb d.hn d.step d.small).2.2
  unfold Budget.cost total
  rw [tsum_mul_left]
  linarith only [mul_le_mul_of_nonneg_left h d.hd]

theorem derivative {d : Budget} {f : ℕ → Label} {X : Label}
    (h : d.Corrections f) (start : f 0 = Prod.fst) (lim : Converges f X)
    (z v : Plane) :
    |fderiv ℝ X z v - v.1| ≤ total d * ‖v‖ := by
  have step (n) : dist (fderiv ℝ (f n) z v) (fderiv ℝ (f (n+1)) z v) ≤ d.cost n * ‖v‖ := by
    have bd := h.step n z
    rw [dist_eq_norm] at bd ⊢
    exact ContinuousLinearMap.le_of_opNorm_le _ bd v
  have b := dist_le_tsum_of_dist_le_of_tendsto (fun n => d.cost n * ‖v‖) step
    (d.summable.mul_right _) (lim.slope z v) 0
  simp only [zero_add,start,hasFDerivAt_fst.fderiv,
    Real.dist_eq,tsum_mul_right] at b
  rw [abs_sub_comm]
  exact b.trans (mul_le_mul_of_nonneg_right (cost d) (norm_nonneg _))

variable {q : Plan} {u : Setup q} {f : ℝ} {w : Newton.Allowed q f} {G : ℕ → Lift}
    {m M s E : ℝ} {S : GaugeSurface m M}

def Lifted (S : GaugeSurface m M) (f b E : ℝ) :=
  ∃ g : TiltGraph S.H S.V (1/2) 2 f b, (∀ z, (z,g.mom z) ∈ S.U.S) ∧
    AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ ∧ Corrected g.A E

theorem corrected_graph (h : u.Sequence w G) (init : Newton.slice (u.seed s).X = Prod.fst)
    (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible s S.U)
    (small : total q.run.budget ≤ E)
    {b : ℝ} (lim : Tendsto (fun i => (G i s).b.re) atTop (𝓝 b)) :
    Lifted S f b E := by
  let o := h.realOrbit init hs comp
  obtain ⟨X,cx,_⟩ := o.cx.limit
  obtain ⟨W,cw,_⟩ := o.cw.limit
  obtain ⟨g,ins,ex,ew⟩ := o.specified_labels cx.point cw.point lim
  obtain ⟨x,y⟩ := h.analytic strip_analytic hs
  have ax' : AnalyticOnNhd ℝ g.X univ := by rw [ex]; exact x _ cx.point
  have aw' : AnalyticOnNhd ℝ g.W univ := by rw [ew]; exact y _ cw.point
  obtain ⟨A,ca,xa,ax⟩ := label_inverse g.cx g.small
  have an := analytic_label_inverse ax' ca xa ax
  refine ⟨g.graph A ca xa ax,?_,?_,an,g.X,ax',funext xa,?_⟩
  · intro z
    rw [g.graph_mom]
    have hz := ins (A z,z.2)
    unfold Newton.state at hz
    rw [xa,Prod.mk.eta] at hz
    exact hz
  · intro z _
    exact (aw' (A z,z.2) (mem_univ _)).comp (f := fun w => (A w,w.2))
      ((an z (mem_univ _)).prod analyticAt_snd)
  intro z v
  rw [ex]
  exact (derivative o.cx o.init cx z v).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))

theorem corrected_period (h : u.Sequence w G) (seed : u.seed = flatLift)
    (hs : (s:ℂ) ∈ ball (0:ℂ) q.ρ) (comp : u.Compatible s S.U)
    (small : total q.run.budget ≤ E) (pm : 0 < m) (pM : 0 < M) :
    Lifted S f (S.period f) E := by
  obtain ⟨F,_,lim⟩ := h.period_limit (b := 0) (by rw [seed]; exact fun _ _ => rfl)
  have init : Newton.slice (u.seed s).X = Prod.fst := by
    rw [seed]
    funext z
    exact Complex.ofReal_re z.1
  obtain ⟨g,hg,k⟩ := corrected_graph h init hs comp small
    (Complex.continuous_re.continuousAt.tendsto.comp (lim _ hs).2)
  rw [S.period_eq pm pM (f := f) (b := (F s).re) ⟨g,hg⟩]
  exact ⟨g,hg,k⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
