/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowTrack

/-! # Analytic continuation of uniform vector-valued patches -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r M : ℝ}

def Disk (f : Input → E) (p : Input) (r M : ℝ) :=
  ∃ G : Point → E, AnalyticOnNhd ℂ G (ball (emb p) r) ∧
    (∀ z ∈ ball (emb p) r, ‖G z‖ ≤ M) ∧ ∀ q ∈ ball p r, G (emb q) = f q

theorem disks [CompleteSpace E] {K : Set Input} {f : Input → E} (cp : IsCompact K) (G : Point → E)
    (an : ∀ p ∈ K, AnalyticAt ℂ G (emb p)) (e : ∀ p, G (emb p) = f p) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ p ∈ K, Disk f p r M := by
  have ce : Continuous emb := by unfold emb embedPoint; fun_prop
  have op : IsOpen {z | AnalyticAt ℂ G z} :=
    isOpen_iff_mem_nhds.mpr fun _ h => AnalyticAt.eventually_analyticAt h
  obtain ⟨r,pr,sub⟩ := (cp.image ce).exists_cthickening_subset_open op (image_subset_iff.mpr an)
  obtain ⟨M,bd⟩ := (cp.image ce).cthickening.exists_bound_of_continuousOn
    (f := G) (fun _ h => (show AnalyticAt ℂ _ _ from sub h).continuousAt.continuousWithinAt)
  refine ⟨r,max 1 M,pr,zero_lt_one.trans_le (le_max_left _ _),fun p hp => ?_⟩
  have i : ball (emb p) r ⊆ cthickening r (emb '' K) :=
    fun _ hz => thickening_subset_cthickening _ _
      (mem_thickening_iff.mpr ⟨emb p,mem_image_of_mem _ hp,hz⟩)
  exact ⟨G,fun _ hz => sub (i hz),fun z hz => (bd z (i hz)).trans (le_max_right _ _),
    fun q _ => e q⟩

theorem Disk.comp {p : Input} {f : Input → Input} {h : Input → E}
    {r' N : ℝ} (d : Disk (emb ∘ f) p r M) (pr : 0 < r) (pm : 0 < M)
    (g : Disk h (f p) r' N) : Disk (h ∘ f) p (safeRadius r (2*M) r') N := by
  obtain ⟨G,ag,bg,eg⟩ := d
  obtain ⟨H,ah,bh,eh⟩ := g
  have ctr : G (emb p) = emb (f p) := eg _ (mem_ball_self pr)
  have bound (z) (hz : z ∈ ball (emb p) r) : ‖G z - emb (f p)‖ ≤ 2*M := by
    rw [← ctr]
    exact (norm_sub_le _ _).trans (by linarith [bg z hz,bg _ (mem_ball_self pr)])
  have sub := safe_map (ε := r') pr (by positivity) ag bound ctr
  have small : safeRadius r (2*M) r' ≤ r := (min_le_left _ _).trans (half_le_self pr.le)
  refine ⟨H ∘ G,fun z hz => (ah _ (sub hz)).comp (ag _ (ball_subset_ball small hz)),
    fun _ hz => bh _ (sub hz),?_⟩
  intro y hy
  have m := sub (show emb y ∈ ball (emb p) (safeRadius r (2*M) r') by rwa [mem_ball,emb_dist])
  have e : G (emb y) = emb (f y) := eg y (ball_subset_ball small hy)
  rw [e,mem_ball,emb_dist] at m
  rw [Function.comp_apply,e]
  exact eh _ m

theorem Disk.restrict {p : Input} {f : Input → E} {s : ℝ}
    (d : Disk f p r M) (le : s ≤ r) : Disk f p s M := by
  obtain ⟨G,ag,bg,eg⟩ := d
  exact ⟨G,ag.mono (ball_subset_ball le),fun _ h => bg _ (ball_subset_ball le h),
    fun _ h => eg _ (ball_subset_ball le h)⟩

theorem Disk.canonical {p : Input} {f : Input → Space} (d : Disk (liftVector ∘ f) p r M) :
    AnalyticOnNhd ℂ (vector f) (ball (emb p) r) ∧ ∀ z ∈ ball (emb p) r, ‖vector f z‖ ≤ M := by
  obtain ⟨G,ag,bg,eg⟩ := d
  have eq : EqOn (vector f) G (ball (emb p) r) := by
    intro z hz
    funext i
    have l : Patch (fun q => f q i) p r (fun z => G z i) := by
      refine ⟨fun w hw => (((ContinuousLinearMap.proj i : Vector3 →L[ℂ] ℂ).analyticAt _).comp
        (ag w hw)).differentiableAt,?_⟩
      intro q hq
      rw [mem_ball,emb_dist] at hq
      rw [eg q hq]
      rfl
    exact l.agree hz
  exact ⟨fun _ h => (ag _ h).congr (eq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds h)),
    fun z h => (eq h).symm ▸ bg z h⟩

end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
