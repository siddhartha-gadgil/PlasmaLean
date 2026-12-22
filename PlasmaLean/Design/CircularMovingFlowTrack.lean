/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowFinite

/-! # Uniform complex neighborhoods of bounded physical trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel





def trackPoint (V : Space → Space) (p : Input) : Input := (p.1,track V p.2 p.1)

def RunsIn (K : Set Input) (U : Set Space) (V : Space → Space) (p : Input) :=
  |p.1| ≤ 2*π ∧ Travels U V (2*π) p.2 ∧
  ∀ t ∈ uIcc 0 p.1, (t,track V p.2 t) ∈ K

theorem track_disk {K : Set Input} {W : Space → Space} {S : Set Space} {δ : ℝ}
    (cp : IsCompact K) (pd : 0 < δ) (w : VacuumField (thickening δ S) W)
    (inc : MapsTo point K (thickening (δ/2) S))
    (pos : ∀ p ∈ K, 0 < angular p.1 (W (point p))) :
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ ε) →
      ∀ p, RunsIn K (thickening δ S) V p → ∃ G : Point → Point,
        AnalyticOnNhd ℂ G (ball (emb p) r) ∧
        (∀ z ∈ ball (emb p) r, ‖G z - emb (trackPoint V p)‖ ≤ M) ∧
        ∀ q ∈ ball p r, RunsIn K (thickening δ S) V q → G (emb q) = emb (trackPoint V q) := by
  obtain ⟨r,M,ε,pr,pm,pe,out⟩ := short_flow cp pd w inc pos
  obtain ⟨d,C,η,dp,pc,pη,vel⟩ := common_flow cp pd w inc pos
  obtain ⟨ρ,pρ,long⟩ := finite_flow pr pm pc (2*π)
  refine ⟨ρ,2*M,min ε η,pρ,by positivity,by positivity,?_⟩
  intro V v bd p hp
  have flow := out V v fun y hy => (bd y hy).trans (min_le_left _ _)
  have speed := vel V v fun y hy => (bd y hy).trans (min_le_right _ _)
  have ctl (q : Input) (hq : RunsIn K (thickening δ S) V q) :
      ControlledLeg V C (track V q.2) 0 q.1 := by
    intro t ht
    have hh : t ∈ Icc (-(2*π)) (2*π) := by
      have l : dist t 0 ≤ dist (0:ℝ) q.1 := Real.dist_le_of_mem_uIcc ht left_mem_uIcc
      rw [Real.dist_eq,Real.dist_eq,sub_zero,zero_sub,abs_neg] at l
      exact abs_le.mp (l.trans hq.1)
    refine ⟨(track_solution v hq.2.1 t hh).1,?_⟩
    obtain ⟨F,_,b,e⟩ := speed _ (hq.2.2 t ht)
    have est := b _ (mem_ball_self dp)
    rw [e _ (mem_ball_self dp)] at est
    simpa [emb,embedPoint,Prod.norm_def] using est
  obtain ⟨H,ah,bh,eh⟩ := long (by simpa using hp.1 : |p.1-0| ≤ 2*π)
    (ctl p hp) (fun t ht => flow _ (hp.2.2 t ht))
  let g := fun z : Point => (((0:ℂ),z.2),z.1)
  have a (z) : AnalyticAt ℂ g z := (analyticAt_const.prod analyticAt_snd).prod analyticAt_fst
  have e (q) (hq : RunsIn K (thickening δ S) V q) :
      g (emb q) = legArg (track V q.2) 0 q.1 := by
    simp [legArg,g,emb,(track_path v hq.2.1).1]
  have sub : MapsTo g (ball (emb p) ρ) (ball (legArg (track V p.2) 0 p.1) ρ) := by
    intro z hz
    rw [← e p hp,mem_ball,Prod.dist_eq]
    simp only [g,Prod.dist_eq,dist_self]
    rw [mem_ball,Prod.dist_eq] at hz
    exact max_lt (max_lt pρ (max_lt_iff.mp hz).2) (max_lt_iff.mp hz).1
  refine ⟨H ∘ g,fun z hz => (ah _ (sub hz)).comp (a z),fun _ hz => bh _ (sub hz),?_⟩
  intro q hq ok
  have i := sub (show emb q ∈ ball (emb p) ρ by rwa [mem_ball,emb_dist])
  rw [e q ok] at i
  rw [Function.comp_apply,e q ok]
  exact eh (ctl q ok) i

end Persist
end PlasmaLean.Circular.Construction.Flow
