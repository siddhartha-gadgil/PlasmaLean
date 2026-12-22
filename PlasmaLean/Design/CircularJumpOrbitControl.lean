/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpOrbit

/-! # Scaled control of periods and analytic graphs relative to the seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton.Setup
open Set Filter Topology Metric

theorem scaled_period_graph {q : Plan} {u : Setup q} {a δ ω : ℝ} {b : ℂ}
    (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1)
    (w : Allowed q ω) (tube : u.Tube ω) (near : |ω-u.a| ≤ a*q.e/2)
    (period : ∀ v ∈ ball (0:ℂ) q.ρ, (u.seed v).b = b) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 (a*δ)) ∧
      (∀ v ∈ ball (0:ℂ) (a*δ), ‖B v-b‖ ≤ a*(q.r/2)) ∧
      ∀ {H V : Ham} {m M t : ℝ} {U : Domain H V m M},
        slice (u.seed t).X = Prod.fst → |t| < a*δ → u.Compatible t U →
        ∃ G : TiltGraph H V (1/2) 2 ω (B t).re, (∀ z, (z,G.mom z) ∈ U.S) ∧
          AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ ∧
          Controlled G (q.s/2) q.L (a*(q.r/2)) (u.seed t).X (u.seed t).W := by
  obtain ⟨f,it⟩ := scaled_iteration h pa ha w tube near
  have sub := ball_subset_ball (x := (0:ℂ)) ((h.le ha).trans (half_le_self q.disc.le))
  obtain ⟨B,an,lim⟩ := it.period_limit (fun v hv => period v (sub hv))
  have bd := q.scaled_total a pa ha
  refine ⟨B,an,fun v hv => (lim v hv).1.trans bd,?_⟩
  intro H V m M t U seed ht comp
  have mem : (t:ℂ) ∈ ball (0:ℂ) (a*δ) := by simpa [mem_ball] using ht
  obtain ⟨X,W,hx,hw⟩ := it.scaled_limit mem
  obtain ⟨G,inside,af,aa,xa,ax,fw⟩ := it.specified_graph seed mem comp
    (β := (B t).re) (Complex.continuous_re.continuousAt.tendsto.comp (lim _ mem).2) hx.lim hw.lim
  have hs : 0 < q.s/2 := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have re (i) := (it.st i).smooth.real _ mem (Complex.ofReal_im t)
  have rx : RealTrace X := by
    intro x y
    have l := hx.lim (x,y) (by change ((x:ℂ),(y:ℂ)) ∈ strip (q.s/2); simp [strip,hs])
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp l)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((re i).1 x y).symm))
  have rw' : RealTrace W := by
    intro x y
    have l := hw.lim (x,y) (by change ((x:ℂ),(y:ℂ)) ∈ strip (q.s/2); simp [strip,hs])
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp l)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((re i).2 x y).symm))
  refine ⟨G,inside,af,aa,X,W,hx.analytic,hw.analytic,rx,rw',xa,ax,fw,?_⟩
  intro z hz
  exact ⟨(hx.bound z hz).trans (by rw [one_div,inv_mul_eq_div]; gcongr; exact bd),
    (hw.bound z hz).trans (mul_le_mul_of_nonneg_left bd
      (by positivity : 0 ≤ q.L^2+1+‖z.1‖+(1+|ω|)*‖z.2‖)),
    (hx.dbound z hz).trans bd,(hw.dbound z hz).trans bd⟩

end PlasmaLean.Circular.CoilControl.Newton.Setup
