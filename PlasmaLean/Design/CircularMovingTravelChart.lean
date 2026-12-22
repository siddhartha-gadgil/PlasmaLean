/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTravelExtension

/-! # Physical travel charts on a compact launch set -/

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


theorem SweepChart.compact {K : Set Travel.Point} (cp : IsCompact K)
    {G : Travel.Point → Vector3} (an : AnalyticOnNhd ℂ G K) :
    ∃ M : ℝ, 0 < M ∧ SweepChart K M G := by
  have localLip : LocallyLipschitzOn K G := by
    intro p hp
    obtain ⟨k,V,hv,lip⟩ := ((an p hp).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨k,V,mem_nhdsWithin_of_mem_nhds hv,lip⟩
  obtain ⟨k,lip⟩ := localLip.exists_lipschitzOnWith_of_compact cp
  obtain ⟨B,bd⟩ := cp.exists_bound_of_continuousOn lip.continuousOn
  refine ⟨max 1 (max B k),lt_of_lt_of_le zero_lt_one (le_max_left _ _),an,
    fun p hp => (bd p hp).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro p hp q hq
  simp only [← dist_eq_norm]
  exact (lip.dist_le_mul p hp q hq).trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

theorem SweepChart.restrict {K O : Set Travel.Point} {G : Travel.Point → Vector3} {M N : ℝ}
    (h : SweepChart K M G) (sub : O ⊆ K) (le : M ≤ N) : SweepChart O N G :=
  ⟨fun z hz => h.analytic z (sub hz),fun z hz => (h.bd z (sub hz)).trans le,
    fun p hp q hq => (h.lip p (sub hp) q (sub hq)).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem travel_extensions {K : Set Travel.Input} (cp : IsCompact K)
    {g l : Travel.Input → Space} (ag : AnalyticOnNhd ℝ g K) (al : AnalyticOnNhd ℝ l K) :
    ∃ (O : Set Travel.Point) (M : ℝ), IsOpen O ∧ 0 < M ∧
      (∀ p ∈ K, Travel.emb p ∈ O) ∧ SweepChart O M (Travel.vector g) ∧
      SweepChart O M (Travel.vector l) := by
  have ce : Continuous Travel.emb := by unfold Travel.emb embedPoint; fun_prop
  have ck := cp.image ce
  let U := {p | AnalyticAt ℂ (Travel.vector g) p ∧ AnalyticAt ℂ (Travel.vector l) p}
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    h.1.eventually_analyticAt.and h.2.eventually_analyticAt
  have sub : Travel.emb '' K ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(Travel.vector_spec (ag p hp)).1,(Travel.vector_spec (al p hp)).1⟩
  obtain ⟨r,pr,inc⟩ := ck.exists_cthickening_subset_open op sub
  obtain ⟨M,pm,hg⟩ := SweepChart.compact ck.cthickening (G := Travel.vector g)
    (fun _ h => (inc h).1)
  obtain ⟨N,_,hl⟩ := SweepChart.compact ck.cthickening (G := Travel.vector l)
    (fun _ h => (inc h).2)
  exact ⟨thickening r (Travel.emb '' K),max M N,isOpen_thickening,pm.trans_le (le_max_left _ _),
    fun p hp => self_subset_thickening pr _ (mem_image_of_mem _ hp),
    hg.restrict (thickening_subset_cthickening _ _) (le_max_left _ _),
    hl.restrict (thickening_subset_cthickening _ _) (le_max_right _ _)⟩

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space}

theorem travel_analytic (d : SectionWitness F R z ι) (vac : VacuumField V B)
    {q : ℝ × Plane} (ins : q.2 ∈ strip d) (tim : q.1 ∈ Ioo (-(2*π)) (2*π))
    (tr : Travels V B (2*π) (d.chart.C q.2)) :
    AnalyticAt ℝ (travelChart d B) q ∧ AnalyticAt ℝ (B ∘ travelChart d B) q := by
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have a : AnalyticAt ℝ (fun w : ℝ × Plane => (d.chart.C w.2,w.1)) q :=
    ((chart _ ins).1.comp analyticAt_snd).prod analyticAt_fst
  have near : ∀ᶠ z in 𝓝 (d.chart.C q.2), Travels V B (2*π) z := by
    have c {E : Type} [MetricSpace E] (f : Space → E) :
        TendstoUniformlyOn (fun _ : Plane => f) f (𝓝 (d.chart.C q.2)) V :=
      Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
        Eventually.of_forall fun _ _ _ => by simpa using pe
    have m (t) (ht : t ∈ Icc (-(2*π)) (2*π)) := (track_solution vac tr t ht).2.1
    exact (joint two_pi_pos.le (track_path vac tr) vac vac.isOpen m m
      (fun t ht => (track_solution vac tr t ht).2.2) (Eventually.of_forall fun _ => vac)
      (c B) (c (fderiv ℝ B)) tendsto_id).1.mono fun _ e => e.1
  have b := sweep_joint (y := track B) vac
    (near.mono fun _ t =>
      ⟨(track_path vac t).1,track_solution vac t⟩) (abs_lt.mpr tim)
  have c : ContDiffAt ℝ ⊤ point (q.1,track B (d.chart.C q.2) q.1) := by
    unfold point position circle
    fun_prop
  have e : AnalyticAt ℝ (travelChart d B) q :=
    c.analyticAt.comp (f := fun w : ℝ × Plane => (w.1,track B (d.chart.C w.2) w.1))
      (analyticAt_fst.prod (b.comp (f := fun w : ℝ × Plane => (d.chart.C w.2,w.1)) a))
  exact ⟨e,(vac.analyticOnNhd _ (track_solution vac tr _ (Ioo_subset_Icc_self tim)).2.1).comp (f := travelChart d B) e⟩

theorem travel_charts (d : SectionWitness F R z ι) (vac : VacuumField V B)
    {K : Set (ℝ × Plane)} (cp : IsCompact K) (ins : ∀ p ∈ K, p.2 ∈ strip d)
    (tim : ∀ p ∈ K, p.1 ∈ Ioo (-(2*π)) (2*π))
    (tr : ∀ p ∈ K, Travels V B (2*π) (d.chart.C p.2)) :
    ∃ (O : Set (ℂ × Angles)) (M : ℝ) (G L : ℂ × Angles → Vector3), IsOpen O ∧ 0 < M ∧
      (∀ p ∈ K, ((p.1:ℂ),embedPoint p.2) ∈ O) ∧ SweepChart O M G ∧ SweepChart O M L ∧
      travelLift d B O G ∧ ∀ (s : ℝ) (q : Plane), ((s:ℂ),embedPoint q) ∈ O →
        L (s,embedPoint q) = liftVector (B (travelChart d B (s,q))) := by
  have a (p) (hp : p ∈ K) := travel_analytic d vac (q := p) (ins p hp) (tim p hp) (tr p hp)
  obtain ⟨O,M,op,pm,sub,hg,hl⟩ :=
    travel_extensions cp (fun p hp => (a p hp).1) (fun p hp => (a p hp).2)
  exact ⟨O,M,_,_,op,pm,sub,hg,hl,fun s q _ => Travel.vector_real _ (s,q),
    fun s q _ => Travel.vector_real _ (s,q)⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
