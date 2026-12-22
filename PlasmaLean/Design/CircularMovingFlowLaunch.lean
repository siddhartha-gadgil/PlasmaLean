/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowTube

/-! # Complex charts from a compact set of initial labels -/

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

namespace Travel



theorem launch_disks {L : Set Input} {f : Input → Input} (cp : IsCompact L)
    (an : AnalyticOnNhd ℝ f L) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ p ∈ L, Disk (emb ∘ f) p r M := by
  let a := fun x => (f x).1
  let b := fun x => (f x).2.1
  let c := fun x => (f x).2.2
  let G := fun z => (extend a z,extend b z,extend c z)
  have real (h : Input → ℝ) (x : Input) : extend h (emb x) = (h x : ℂ) := by
    by_cases k : ∃ v, Continues h (emb x) v
    · obtain ⟨y,r,F,p,m,e⟩ := k.choose_spec
      exact (p.agree m).trans (p.eq _ m)
    rw [extend,dite_eq_right k]
    rfl
  refine disks cp G ?_ (fun p => Prod.ext (real a p) (Prod.ext (real b p) (real c p)))
  intro p hp
  have aa : AnalyticAt ℝ a p := analyticAt_fst.comp (an p hp)
  have bc : AnalyticAt ℝ (fun x => (f x).2) p := analyticAt_snd.comp (an p hp)
  have ab : AnalyticAt ℝ b p := analyticAt_fst.comp bc
  have ac : AnalyticAt ℝ c p := analyticAt_snd.comp bc
  exact (extend_spec aa).1.prod ((extend_spec ab).1.prod (extend_spec ac).1)

end Travel
open Travel

theorem flow_charts {K L : Set Input} {W : Space → Space} {S : Set Space} {δ η : ℝ}
    (cp : IsCompact K) (pd : 0 < δ) (w : VacuumField (thickening δ S) W)
    (inc : MapsTo point K (thickening (δ/2) S))
    (pos : ∀ p ∈ K, 0 < angular p.1 (W (point p))) (cl : IsCompact L)
    {f : Input → Input} (an : AnalyticOnNhd ℝ f L) (pe : 0 < η) :
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ ε) →
      (∀ p ∈ L, ∀ q ∈ ball (f p) η, RunsIn K (thickening δ S) V q) →
      let O := thickening r (emb '' L)
      let G := point ∘ trackPoint V ∘ f
      SweepChart O M (vector G) ∧ SweepChart O M (vector (V ∘ G)) := by
  obtain ⟨a,A,pa,pA,start⟩ := launch_disks cl an
  obtain ⟨b,B,ε,pb,pB,pε,mid⟩ := track_disk cp pd w inc pos
  obtain ⟨c,C,pc,pC,last⟩ := point_disks cp pd w inc
  have ce : Continuous emb := by unfold emb embedPoint; fun_prop
  obtain ⟨D,bd⟩ := cp.exists_bound_of_continuousOn ce.continuousOn
  let R := min b η
  let N := B + |D|
  let T := safeRadius R (2*N) c
  let r := safeRadius a (2*A) T
  have pR : 0 < R := lt_min pb pe
  have pN : 0 < N := by unfold N; positivity
  have pT : 0 < T := safeRadius_pos pR (by positivity) pc
  have pr : 0 < r := safeRadius_pos pa (by positivity) pT
  refine ⟨r/4,max C (8*C/r),min ε 1,by positivity,pC.trans_le (le_max_left _ _),by positivity,?_⟩
  intro V v small near O G
  have m := mid V v (fun z hz => (small z hz).trans (min_le_left _ _))
  have l := last V v (fun z hz => (small z hz).trans (min_le_right _ _))
  have both (p) (hp : p ∈ L) :
      Disk (liftVector ∘ G) p r C ∧ Disk (liftVector ∘ V ∘ G) p r C := by
    have k := near p hp _ (mem_ball_self pe)
    have i : trackPoint V (f p) ∈ K := k.2.2 _ right_mem_uIcc
    obtain ⟨H,ah,bh,eh⟩ := m _ k
    have d : Disk (emb ∘ trackPoint V) (f p) R N := by
      have rb : R ≤ b := min_le_left _ _
      refine ⟨H,ah.mono (ball_subset_ball rb),?_,fun y hy =>
        eh y (ball_subset_ball rb hy) (near p hp y (ball_subset_ball (min_le_right _ _) hy))⟩
      intro z hz
      exact (norm_le_norm_sub_add (H z) (emb (trackPoint V (f p)))).trans
        (add_le_add (bh z (ball_subset_ball rb hz)) ((bd _ i).trans (le_abs_self D)))
    exact ⟨(start p hp).comp pa pA (d.comp pR pN (l _ i).1),
      (start p hp).comp pa pA (d.comp pR pN (l _ i).2)⟩
  exact ⟨tube_chart pr pC (fun p hp => (both p hp).1),tube_chart pr pC (fun p hp => (both p hp).2)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
