/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowChart

/-! # Complex cylindrical speeds uniform over small vacuum perturbations -/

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


private theorem near_map {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] {K : Set A} (cp : IsCompact K)
    {f : A → B} (cf : Continuous f) {δ : ℝ} (pd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K, MapsTo f (ball p r) (ball (f p) δ) := by
  obtain ⟨r,pr,hr⟩ := Metric.uniformContinuousOn_iff.mp
    ((cp.cthickening (r := 1)).uniformContinuousOn_of_continuous cf.continuousOn) δ pd
  refine ⟨min r 1,by positivity,?_⟩
  intro p hp z hz
  obtain ⟨a,b⟩ := lt_min_iff.mp (mem_ball.mp hz)
  exact hr _ (thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨p,hp,b⟩))
    _ (self_subset_cthickening _ hp) a

end Travel
open Travel

theorem common_flow {K : Set Input} {W : Space → Space} {S : Set Space} {δ : ℝ}
    (cp : IsCompact K) (pd : 0 < δ) (w : VacuumField (thickening δ S) W)
    (inc : MapsTo point K (thickening (δ/2) S))
    (pos : ∀ p ∈ K, 0 < angular p.1 (W (point p))) :
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ ε) → ∀ p ∈ K, ∃ F : Point → Point,
      AnalyticOnNhd ℂ F (ball (emb p) r) ∧ (∀ z ∈ ball (emb p) r, ‖F z‖ ≤ M) ∧
      ∀ y ∈ ball p r, F (emb y) = emb (1,speedOf V y.1 y.2) := by
  have inc' : MapsTo point K (thickening δ S) :=
    fun _ h => thickening_mono (by linarith : δ/2 ≤ δ) _ (inc h)
  obtain ⟨d,M,pd',pm,ctrl⟩ := perturbed_control cp w inc' pos
  have ce : Continuous emb := by unfold emb embedPoint; fun_prop
  obtain ⟨a,pa,small⟩ := Travel.near_map cp point_smooth.continuous
    (show 0 < δ/2000 by positivity)
  have hol : AnalyticOnNhd ℂ (vector point) (emb '' K) := by
    rintro _ ⟨p,_,rfl⟩
    exact (vector_spec (point_an p)).1
  have op : IsOpen {p | AnalyticAt ℂ (vector point) p} :=
    isOpen_iff_mem_nhds.mpr fun _ h => AnalyticAt.eventually_analyticAt h
  obtain ⟨l,pl,sub⟩ := (cp.image ce).exists_cthickening_subset_open op (fun _ h => hol _ h)
  obtain ⟨b,pb,tiny⟩ := Metric.uniformContinuousOn_iff.mp
    ((cp.image ce).cthickening.uniformContinuousOn_of_continuous
      (f := vector point) (fun _ h => (show AnalyticAt ℂ _ _ from sub h).continuousAt.continuousWithinAt))
    (δ/2000) (by positivity)
  let r := min a (min b (min d l))
  refine ⟨r,M,d/4,by unfold r; positivity,pm,by positivity,?_⟩
  intro V v bd p hp
  obtain ⟨G,an,bg,eq⟩ := collar_extension (u := 1) (N := d/4) pd v w
    (by simpa only [one_pow,one_mul] using bd) (inc hp)
  let F := fun z => perturbed W (z,G (vector point z))
  have step (z) (hz : z ∈ ball (emb p) r) : AnalyticAt ℂ F z ∧ ‖F z‖ ≤ M := by
    obtain ⟨_,b',d',l'⟩ := (show dist z (emb p) < a ∧ dist z (emb p) < b ∧
        dist z (emb p) < d ∧ dist z (emb p) < l by simpa [mem_ball,r] using hz)
    have mem : z ∈ cthickening l (emb '' K) := thickening_subset_cthickening _ _
      (mem_thickening_iff.mpr ⟨emb p,mem_image_of_mem _ hp,l'⟩)
    have ag : vector point z ∈ ball (liftVector (point p)) (δ/2000) := by
      rw [← vector_real]
      exact tiny _ mem _ (self_subset_cthickening _ (mem_image_of_mem _ hp)) b'
    have az := (an _ ag).comp (show AnalyticAt ℂ (vector point) z from sub mem)
    have bv : G (vector point z) ∈ ball (0 : Vector3) d := by
      rw [mem_ball,dist_zero_right]; linarith [bg _ ag]
    have res := ctrl p hp z d' _ bv
    exact ⟨res.1.comp (x := z) (f := fun z => (z,G (vector point z))) (analyticAt_id.prod az),res.2⟩
  refine ⟨F,fun z hz => (step z hz).1,fun z hz => (step z hz).2,?_⟩
  intro y hy
  have hp' : point y ∈ ball (point p) (δ/2000) :=
    small p hp (ball_subset_ball (min_le_left _ _) hy)
  unfold F perturbed
  rw [vector_real,vector_real,eq _ hp',Function.comp_apply,
    show liftVector (W (point y)) + liftVector (V (point y) - W (point y)) = liftVector (V (point y))
      by ext i; simp [liftVector],rawSpeed_real]

end Persist
end PlasmaLean.Circular.Construction.Flow
