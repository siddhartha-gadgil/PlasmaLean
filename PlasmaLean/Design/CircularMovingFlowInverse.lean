/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowLocal

/-! # Composing planar disks with partial inverses -/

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


variable {P C : Plane → Plane}

theorem disk_comp (a : HolDisk C x r M) (pr : 0 < r) (pm : 0 < M)
    (b : HolDisk P (C x) R N) : HolDisk (P ∘ C) x (safeRadius r M R) N := by
  obtain ⟨G,ag,bg,eg⟩ := a
  obtain ⟨H,ah,bh,eh⟩ := b
  have sub := safe_map (ε := R) pr pm ag bg (eg _ (mem_ball_self pr))
  have small : safeRadius r M R ≤ r := (min_le_left _ _).trans (half_le_self pr.le)
  refine ⟨H ∘ G,fun z hz => (ah _ (sub hz)).comp (ag _ (ball_subset_ball small hz)),
    fun _ hz => bh _ (sub hz),?_⟩
  intro y hy
  have m := sub (show embedPoint y ∈ ball (embedPoint x) (safeRadius r M R) by rwa [mem_ball,embed_dist])
  rw [eg _ (ball_subset_ball small hy),mem_ball,embed_dist] at m
  rw [Function.comp_apply,eg _ (ball_subset_ball small hy)]
  exact eh _ m

theorem scalar_comp (a : HolDisk C x r M) (pr : 0 < r) (pm : 0 < M)
    (b : HolScalar f (C x) R N) : HolScalar (f ∘ C) x (safeRadius r M R) N := by
  obtain ⟨G,ag,bg,eg⟩ := a
  obtain ⟨H,ah,bh,eh⟩ := b
  have sub := safe_map (ε := R) pr pm ag bg (eg _ (mem_ball_self pr))
  have small : safeRadius r M R ≤ r := (min_le_left _ _).trans (half_le_self pr.le)
  refine ⟨H ∘ G,fun z hz => (ah _ (sub hz)).comp (ag _ (ball_subset_ball small hz)),
    fun _ hz => bh _ (sub hz),?_⟩
  intro y hy
  have m := sub (show embedPoint y ∈ ball (embedPoint x) (safeRadius r M R) by rwa [mem_ball,embed_dist])
  rw [eg _ (ball_subset_ball small hy),mem_ball,embed_dist] at m
  rw [Function.comp_apply,eg _ (ball_subset_ball small hy)]
  exact eh _ m

def LocalInverse (C : Plane → Plane) (y : Plane) (r M : ℝ) :=
  ∃ D : Plane → Plane, HolDisk D (C y) r M ∧ ∀ᶠ w in 𝓝 y, D (C w) = w

theorem inverse_disks {K : Set Plane} (cp : IsCompact K) (ac : AnalyticOnNhd ℝ C K)
    (det : ∀ z ∈ K, (fderiv ℝ C z).det ≠ 0) :
    ∃ r M, 0 < r ∧ 0 < M ∧ ∀ y ∈ K, LocalInverse C y r M := by
  apply collect cp
  · rintro _ _ _ _ _ ⟨D,d,e⟩ l m
    exact ⟨D,disk_mono d l m,e⟩
  intro x hx
  obtain ⟨D,a,e,_⟩ := inverse_chart (ac _ hx) (det _ hx)
  obtain ⟨r,M,pr,pm,k⟩ := disk_near a
  refine ⟨r,M,pr,pm,?_⟩
  filter_upwards [(ac _ hx).continuousAt.eventually k,e.eventually_nhds] with y h i
  exact ⟨D,h,i⟩

theorem disk_congr (a : HolDisk P x r M) (pr : 0 < r) (an : AnalyticOnNhd ℝ T (ball x r))
    (e : P =ᶠ[𝓝 x] T) : HolDisk T x r M := by
  obtain ⟨G,ag,bg,eg⟩ := a
  have ap : AnalyticOnNhd ℝ P (ball x r) := by
    let proj := fun z : Angles => (z.1.re,z.2.re)
    have p (z) : AnalyticAt ℝ proj z :=
      ((Complex.reCLM.analyticAt _).comp analyticAt_fst).prod
        ((Complex.reCLM.analyticAt _).comp analyticAt_snd)
    intro y hy
    have b := ag (embedPoint y) (by rwa [mem_ball,embed_dist])
    have c : AnalyticAt ℝ (G ∘ embedPoint) y :=
      (b.restrictScalars (𝕜 := ℝ)).comp (Cauchy.base.analyticAt y)
    apply ((p _).comp c).congr
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [Function.comp_apply,Function.comp_apply,eg z hz]
    rfl
  have same := ap.eqOn_of_preconnected_of_eventuallyEq an (convex_ball _ _).isPreconnected
    (mem_ball_self pr) e
  rw [e.self_of_nhds] at bg
  exact ⟨G,ag,bg,fun y hy => (eg y hy).trans (congrArg embedPoint (same hy))⟩

theorem disk_lift (a : HolDisk P x r M) (pr : 0 < r) (pm : 0 < M)
    (b : LocalInverse C (T x) R N) (pR : 0 < R)
    (an : AnalyticOnNhd ℝ T (ball x (safeRadius r M R))) (eq : ∀ᶠ y in 𝓝 x, C (T y) = P y) :
    HolDisk T x (safeRadius r M R) N := by
  obtain ⟨D,d,e⟩ := b
  rw [eq.self_of_nhds] at d
  have k := safeRadius_pos pr pm pR
  apply disk_congr (disk_comp a pr pm d) k an
  filter_upwards [eq,(an _ (mem_ball_self k)).continuousAt.eventually e] with y hy h
  exact (congrArg D hy.symm).trans h

end SectionDisk
end Persist
end PlasmaLean.Circular.Construction.Flow
