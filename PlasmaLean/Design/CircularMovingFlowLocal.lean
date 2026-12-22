/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowBack

/-! # Local and uniform bounds for analytic planar maps -/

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



namespace SectionDisk
variable {T : Plane → Plane} {f : Plane → ℝ} {x : Plane} {r R M N : ℝ}

theorem disk_mono (h : HolDisk T x r M) (le : R ≤ r) (mn : M ≤ N) : HolDisk T x R N := by
  obtain ⟨G,a,b,e⟩ := h
  exact ⟨G,a.mono (ball_subset_ball le),fun z hz => (b z (ball_subset_ball le hz)).trans mn,
    fun y hy => e y (ball_subset_ball le hy)⟩

theorem scalar_mono (h : HolScalar f x r M) (le : R ≤ r) (mn : M ≤ N) : HolScalar f x R N := by
  obtain ⟨G,a,b,e⟩ := h
  exact ⟨G,a.mono (ball_subset_ball le),fun z hz => (b z (ball_subset_ball le hz)).trans mn,
    fun y hy => e y (ball_subset_ball le hy)⟩

theorem scalar_near (a : AnalyticAt ℝ f x) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ y in 𝓝 x, HolScalar f y r M := by
  obtain ⟨s,ps,G,p,h⟩ := local_analytic_patch a
  obtain ⟨t,pt,sub⟩ := Metric.mem_nhds_iff.mp (h.eventually_analyticAt.and
    (h.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖G (embedPoint x)‖))))
  let r := min s t / 2
  have pr : 0 < r := by unfold r; positivity
  refine ⟨r,‖G (embedPoint x)‖+1,pr,by positivity,?_⟩
  filter_upwards [ball_mem_nhds x pr] with y hy
  have m : ball (embedPoint y) r ⊆ ball (embedPoint x) (min s t) := by
    intro z hz
    have eq : dist (embedPoint y) (embedPoint x) < r := by rwa [embed_dist]
    rw [mem_ball] at hz ⊢
    unfold r at hz eq
    linarith [dist_triangle z (embedPoint y) (embedPoint x)]
  refine ⟨G,fun z hz => (sub (ball_subset_ball (min_le_right _ _) (m hz))).1,
    fun z hz => (sub (ball_subset_ball (min_le_right _ _) (m hz))).2.le,?_⟩
  intro q hq
  exact p.eq _ (ball_subset_ball (min_le_left _ _) (m (by rwa [mem_ball,embed_dist])))

theorem disk_near (a : AnalyticAt ℝ T x) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ y in 𝓝 x, HolDisk T y r M := by
  obtain ⟨r,A,pr,pa,u⟩ := scalar_near (analyticAt_fst.comp a)
  obtain ⟨s,B,ps,pb,v⟩ := scalar_near (analyticAt_snd.comp a)
  refine ⟨min r s,2*(A+B),by positivity,by positivity,?_⟩
  filter_upwards [u,v] with y h k
  obtain ⟨G,ag,bg,eg⟩ := scalar_mono h (min_le_left r s) le_rfl
  obtain ⟨H,ah,bh,eh⟩ := scalar_mono k (min_le_right r s) le_rfl
  let D := fun z => (G z,H z)
  have bd (z) (hz : z ∈ ball (embedPoint y) (min r s)) : ‖D z‖ ≤ A+B := by
    rw [Prod.norm_def]
    exact max_le ((bg z hz).trans (by linarith)) ((bh z hz).trans (by linarith))
  have eq (q) (hq : q ∈ ball y (min r s)) : D (embedPoint q) = embedPoint (T q) :=
    Prod.ext (eg q hq) (eh q hq)
  refine ⟨D,fun z hz => (ag z hz).prod (ah z hz),?_,eq⟩
  intro z hz
  rw [← eq y (mem_ball_self (by positivity))]
  exact (norm_sub_le _ _).trans (by linarith [bd z hz,bd _ (mem_ball_self (by positivity))])

theorem collect {K : Set Plane} (cp : IsCompact K) (P : Plane → ℝ → ℝ → Prop)
    (mono : ∀ x r M s N, P x r M → s ≤ r → M ≤ N → P x s N)
    (loc : ∀ x ∈ K, ∃ r M, 0 < r ∧ 0 < M ∧ ∀ᶠ y in 𝓝 x, P y r M) :
    ∃ r M, 0 < r ∧ 0 < M ∧ ∀ y ∈ K, P y r M := by
  apply cp.induction_on (p := fun S => ∃ r M, 0 < r ∧ 0 < M ∧ ∀ y ∈ S, P y r M)
  · exact ⟨1,1,one_pos,one_pos,fun _ h => h.elim⟩
  · rintro _ _ sub ⟨r,M,a,b,u⟩
    exact ⟨r,M,a,b,fun y h => u y (sub h)⟩
  · rintro _ _ ⟨r,M,a,b,u⟩ ⟨s,N,c,d,v⟩
    refine ⟨min r s,max M N,by positivity,by positivity,fun y h => ?_⟩
    exact h.elim (fun m => mono _ _ _ _ _ (u y m) (min_le_left _ _) (le_max_left _ _))
      (fun m => mono _ _ _ _ _ (v y m) (min_le_right _ _) (le_max_right _ _))
  intro x hx
  obtain ⟨r,M,a,b,u⟩ := loc x hx
  exact ⟨{y | P y r M},mem_nhdsWithin_of_mem_nhds u,r,M,a,b,fun _ h => h⟩

end SectionDisk
end Persist
end PlasmaLean.Circular.Construction.Flow
