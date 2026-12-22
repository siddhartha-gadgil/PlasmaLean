/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowPatch

/-! # Uniform Lipschitz bounds on complex travel tubes -/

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


theorem tube_chart {r M : ℝ} {L : Set Input} {f : Input → Space} (pr : 0 < r) (pm : 0 < M)
    (d : ∀ p ∈ L, Disk (liftVector ∘ f) p r M) :
    SweepChart (thickening (r/4) (emb '' L)) (max M (8*M/r)) (vector f) := by
  let U := thickening (r/4) (emb '' L)
  have center (z) (hz : z ∈ U) : ∃ p ∈ L, dist z (emb p) < r/4 := by
    obtain ⟨_,⟨p,hp,rfl⟩,e⟩ := mem_thickening_iff.mp hz
    exact ⟨p,hp,e⟩
  have localBound (z) (hz : z ∈ U) :
      AnalyticAt ℂ (vector f) z ∧ ‖vector f z‖ ≤ M := by
    obtain ⟨p,hp,e⟩ := center z hz
    obtain ⟨a,b⟩ := (d p hp).canonical
    have m : z ∈ ball (emb p) r := mem_ball.mpr (by linarith)
    exact ⟨a _ m,b _ m⟩
  refine ⟨fun z hz => (localBound z hz).1,fun z hz =>
    (localBound z hz).2.trans (le_max_left _ _),?_⟩
  intro z hz y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  by_cases e : dist z y < r/4
  · obtain ⟨p,hp,u⟩ := center z hz
    obtain ⟨a,b⟩ := (d p hp).canonical
    have i : z ∈ ball (emb p) (r/2) := mem_ball.mpr (by linarith)
    have j : y ∈ ball (emb p) (r/2) := mem_ball.mpr
      (by linarith [dist_triangle y z (emb p),dist_comm y z])
    have bd (q) (hq : q ∈ ball (emb p) (r/2)) :
        ‖fderiv ℂ (vector f) q‖ ≤ 8*M/r := by
      apply (ball_derivative (half_pos pr) a b (y := q) (by rwa [sub_half])).trans
      field_simp; linarith
    exact (convex_ball (emb p) (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (a _ (ball_subset_ball (half_le_self pr.le) hq)).differentiableAt) bd j i
  rw [dist_eq_norm] at e
  have h : 2*M ≤ 8*M/r * ‖z-y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pr]
    nlinarith
  exact (norm_sub_le _ _).trans (by linarith [(localBound z hz).2,(localBound y hy).2])

theorem point_disks {K : Set Input} {W : Space → Space} {S : Set Space} {δ : ℝ}
    (cp : IsCompact K) (pd : 0 < δ) (w : VacuumField (thickening δ S) W)
    (inc : MapsTo point K (thickening (δ/2) S)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y - W y‖ ≤ 1) → ∀ p ∈ K,
        Disk (liftVector ∘ point) p r M ∧ Disk (liftVector ∘ V ∘ point) p r M := by
  obtain ⟨r,A,pr,pa,d⟩ := disks cp (vector point)
    (fun p _ => (vector_spec (point_an p)).1) (vector_real point)
  have an (p) (hp : p ∈ K) : AnalyticAt ℝ (W ∘ point) p :=
    (w.analyticOnNhd _ (thickening_mono (by linarith : δ/2 ≤ δ) _ (inc hp))).comp (point_an p)
  obtain ⟨s,B,ps,pb,e⟩ := disks cp (vector (W ∘ point))
    (fun p hp => (vector_spec (an p hp)).1) (vector_real _)
  obtain ⟨u,pu,gu⟩ := Metric.uniformContinuousOn_iff.mp
    ((cp.cthickening (r := 1)).uniformContinuousOn_of_continuous point_smooth.continuous.continuousOn)
    (δ/2000) (by positivity)
  let R := min (min s (min u 1)) (safeRadius r (2*A) (δ/2000))
  have h : R ≤ safeRadius r (2*A) (δ/2000) := min_le_right _ _
  have l : R ≤ r := h.trans ((min_le_left _ _).trans (half_le_self pr.le))
  have pR : 0 < R := lt_min (by positivity) (safeRadius_pos pr (by positivity) (by positivity))
  refine ⟨R,A+B+2,pR,by positivity,?_⟩
  intro V v bd p hp
  obtain ⟨P,ap,bp,ep⟩ := d p hp
  obtain ⟨Q,aq,bq,eq⟩ := e p hp
  obtain ⟨F,af,bf,ef⟩ := collar_extension (u := 1) (N := 1) pd v w
    (by simpa only [one_pow,one_mul] using bd) (inc hp)
  have ctr : P (emb p) = liftVector (point p) := ep _ (mem_ball_self pr)
  have go := safe_map (ε := δ/2000) pr (show 0 < 2*A by positivity) ap
    (fun z hz => (norm_sub_le _ _).trans (by linarith [bp z hz,bp _ (mem_ball_self pr)]))
    (show P (emb p) = P (emb p) from rfl)
  rw [ctr] at go
  have sub : ball (emb p) R ⊆ ball (emb p) (safeRadius r (2*A) (δ/2000)) := ball_subset_ball h
  have ls : R ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨⟨P,ap.mono (ball_subset_ball l),fun z hz =>
    (bp _ (ball_subset_ball l hz)).trans (by linarith),fun _ hz => ep _ (ball_subset_ball l hz)⟩,
    Q + F ∘ P,?_,?_,?_⟩
  · intro z hz
    exact (aq z (ball_subset_ball ls hz)).add
      ((af _ (go (sub hz))).comp (ap _ (ball_subset_ball l hz)))
  · intro z hz
    apply (norm_add_le _ _).trans
    rw [Function.comp_apply]
    linarith [bq z (ball_subset_ball ls hz),bf _ (go (sub hz))]
  intro y hy
  have hP := ep y (ball_subset_ball l hy)
  have i := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (mem_ball.mp hy)).1).2
  have near : point y ∈ ball (point p) (δ/2000) :=
    gu _ (thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨p,hp,i.2⟩))
      _ (self_subset_cthickening _ hp) i.1
  rw [Pi.add_apply,Function.comp_apply,hP,ef _ near,eq y (ball_subset_ball ls hy)]
  ext i
  simp [liftVector]

end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
