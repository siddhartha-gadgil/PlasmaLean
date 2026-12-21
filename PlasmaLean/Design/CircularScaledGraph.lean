/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledLabels
public import PlasmaLean.Design.CircularScaledUnique

/-! # Strip estimates for prescribed winding at the selected period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

def Controlled {H V : Ham} {ω β : ℝ} (g : TiltGraph H V (1/2) 2 ω β)
    (s L E : ℝ) (X₀ W₀ : Angular) :=
  ∃ X W : Angular, AnalyticOnNhd ℂ X (strip s) ∧ AnalyticOnNhd ℂ W (strip s) ∧
    RealTrace X ∧ RealTrace W ∧
    (∀ z, slice X (g.A z,z.2) = z.1) ∧ (∀ z, g.A (slice X z,z.2) = z.1) ∧
    (∀ z, g.F z = slice W (g.A z,z.2)) ∧
    ∀ z ∈ strip s, dist (X z) (X₀ z) ≤ E/2 ∧
      dist (W z) (W₀ z) ≤ (L^2+1+‖z.1‖+(1+|ω|)*‖z.2‖)*E ∧
      dist (fderiv ℂ X z) (fderiv ℂ X₀ z) ≤ E ∧ dist (fderiv ℂ W z) (fderiv ℂ W₀ z) ≤ E

namespace Setup
variable {q : Plan} {u : Setup q} {a δ ω t β m M : ℝ} {H V : Ham} {U : Domain H V m M}

theorem controlled_graph (h : LinearWindow q δ) (pa : 0 < a) (ha : a ≤ 1)
    (w : Allowed q ω) (tube : u.Tube ω) (near : |ω-u.a| ≤ a*q.e/2)
    (ht : |t| < a*δ) (comp : u.Compatible t U)
    (period : ∀ v ∈ ball (0:ℂ) q.ρ, (u.seed v).b = 0)
    (seed : slice (u.seed t).X = Prod.fst) (pm : 0 < m) (pM : 0 < M)
    (g : TiltGraph H V (1/2) 2 ω β) (ig : ∀ z, (z,g.mom z) ∈ U.S) :
    ∃ G : TiltGraph H V (1/2) 2 ω β, (∀ z, (z,G.mom z) ∈ U.S) ∧
      AnalyticOnNhd ℝ G.F univ ∧ AnalyticOnNhd ℝ G.A univ ∧
      Controlled G (q.s/2) q.L (a*(q.r/2)) (u.seed t).X (u.seed t).W := by
  obtain ⟨f,it⟩ := scaled_iteration h pa ha w tube near
  have mem : (t:ℂ) ∈ ball (0:ℂ) (a*δ) := by simpa [mem_ball] using ht
  have sub := ball_subset_ball (x := (0:ℂ)) ((h.le ha).trans (half_le_self q.disc.le))
  obtain ⟨b,_,_,lim⟩ := (it.disc (fun v hv => period v (sub hv))).limit
  obtain ⟨X,W,hx,hw⟩ := it.scaled_limit mem
  obtain ⟨G,inside,af,aa,xa,ax,fw⟩ := it.specified_graph seed mem comp
    (β := (b t).re) (Complex.continuous_re.continuousAt.tendsto.comp (lim _ mem)) hx.lim hw.lim
  have eq := period_eq U pm pM g G ig inside
  subst β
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
  have bd := q.scaled_total a pa ha
  exact ⟨(hx.bound z hz).trans (by rw [one_div,inv_mul_eq_div]; gcongr; exact bd),
    (hw.bound z hz).trans (mul_le_mul_of_nonneg_left bd
      (by positivity : 0 ≤ q.L^2+1+‖z.1‖+(1+|ω|)*‖z.2‖)),
    (hx.dbound z hz).trans bd,(hw.dbound z hz).trans bd⟩

end Setup

end PlasmaLean.Circular.CoilControl.Newton
