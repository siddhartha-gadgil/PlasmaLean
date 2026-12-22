/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowDisk

/-! # Uniform complex disks of the period map and physical flux -/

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

theorem section_back {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {δ : ℝ} (pd : 0 < δ) :
    let S := range (torusMap R z)
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y-target p y‖ ≤ ε ∧
        ‖fderiv ℝ V y-fderiv ℝ (target p) y‖ ≤ ε) →
      ∀ x ∈ range d.Z, HolDisk (back V (2*π)) x r M ∧ HolScalar (fluxWeight V) x r M := by
  intro S
  have cp : IsCompact S := h.2.2.2.2.1.periodicTorus.isCompact_range_torusMap
  obtain ⟨u,pu,sub⟩ := cp.exists_thickening_subset_open vac.isOpen h.in_domain
  let s := min u δ
  have ps : 0 < s := lt_min pu pd
  have w := vac.mono isOpen_thickening ((thickening_mono (min_le_left u δ) _).trans sub)
  obtain ⟨K,ρ,ε,ck,pρ,pe,inc,pos,run⟩ := section_runs d h inside vac ps
  obtain ⟨a,A,τ,pa,pA,pt,out⟩ := track_disk ck ps w inc pos
  obtain ⟨b,B,pb,pB,last⟩ := point_disks ck ps w inc
  let r := min ρ (min a b)
  refine ⟨r,max A B,min ε (min τ 1),by unfold r; positivity,pA.trans_le (le_max_left _ _),
    by positivity,?_⟩
  intro V v small
  have su : thickening s S ⊆ thickening δ S := thickening_mono (min_le_right _ _) _
  have vv := v.mono isOpen_thickening su
  have k := run V vv fun y hy => ⟨(small y (su hy)).1.trans (min_le_left _ _),
    (small y (su hy)).2.trans (min_le_left _ _)⟩
  have tr := out V vv (fun y hy => (small y (su hy)).1.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have l := last V vv (fun y hy => (small y (su hy)).1.trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  intro x hx
  have traj (y) (hy : y ∈ cthickening ρ (range d.Z)) :=
    k (2*π,y) (by simp [abs_of_pos two_pi_pos]) hy
  have m := traj x (self_subset_cthickening _ hx)
  have endpt (y) (hy : y ∈ cthickening ρ (range d.Z)) :
      trackPoint V (2*π,y) = (2*π,back V (2*π) y) :=
    Prod.ext rfl ((track_path vv (traj y hy).2.1).back_eq two_pi_pos.le).symm
  have start : ((0:ℝ),x) ∈ K := by
    have j := m.2.2 _ left_mem_uIcc
    rw [(track_path vv m.2.1).1] at j
    exact j
  have embed_near (t : ℝ) {y : Angles} (hy : y ∈ ball (embedPoint x) r) :
      ((t:ℂ),y) ∈ ball (emb (t,x)) r := by
    simpa [emb,mem_ball,Prod.dist_eq,show 0 < r by unfold r; positivity] using hy
  have near (t : ℝ) {y : Plane} (hy : y ∈ ball x r) : (t,y) ∈ ball (t,x) r := by
    simpa [mem_ball,Prod.dist_eq,show 0 < r by unfold r; positivity] using hy
  have le : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have lb : r ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  constructor
  · obtain ⟨G,ag,bg,eg⟩ := tr _ m
    refine ⟨fun z => (G (((2*π:ℝ):ℂ),z)).2,?_,?_,?_⟩
    · intro z hz
      have g := ag _ (ball_subset_ball le (embed_near (2*π) hz))
      exact analyticAt_snd.comp (g.comp (x := z) (f := fun u => (((2*π:ℝ):ℂ),u))
        (analyticAt_const.prod analyticAt_id))
    · intro z hz
      have g := bg _ (ball_subset_ball le (embed_near (2*π) hz))
      rw [endpt x (self_subset_cthickening _ hx),Prod.norm_def] at g
      exact (max_le_iff.mp g).2.trans (le_max_left _ _)
    intro y hy
    have c : y ∈ cthickening ρ (range d.Z) := thickening_subset_cthickening _ _
      (mem_thickening_iff.mpr ⟨x,hx,(mem_ball.mp hy).trans_le (min_le_left _ _)⟩)
    have g := eg _ (ball_subset_ball le (near (2*π) hy)) (traj y c)
    rw [endpt _ c] at g
    exact congrArg Prod.snd g
  obtain ⟨G,ag,bg,eg⟩ := (l _ start).2
  refine ⟨fun z => G (0,z) 1,?_,?_,?_⟩
  · intro z hz
    have g := ag _ (ball_subset_ball lb (embed_near 0 hz))
    rw [Complex.ofReal_zero] at g
    exact ((ContinuousLinearMap.proj 1 : Vector3 →L[ℂ] ℂ).analyticAt _).comp
      (g.comp (x := z) (f := fun u => ((0:ℂ),u)) (analyticAt_const.prod analyticAt_id))
  · intro z hz
    have g := bg _ (ball_subset_ball lb (embed_near 0 hz))
    rw [Complex.ofReal_zero] at g
    exact (norm_le_pi_norm _ _).trans (g.trans (le_max_right _ _))
  intro y hy
  have g := congrFun (eg _ (ball_subset_ball lb (near 0 hy))) 1
  simpa [emb,liftVector,fluxWeight,angular] using g

end Persist
end PlasmaLean.Circular.Construction.Flow
