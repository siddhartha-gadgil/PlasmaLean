/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepIntersection

/-! # Trial graphs using the transported annular action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace InteriorSeed
open BandAction
variable {p : Poly} (s : InteriorSeed p)

open RotationSeries

private theorem all_angles {P : ℝ → Prop} (p : Function.Periodic P (2*π))
    (h : ∀ t ∈ Icc (0:ℝ) (2*π), P t) (t : ℝ) : P t := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  rw [← p.sub_zsmul_eq n (x := t)]
  exact h _ (Ico_subset_Icc_self hn)

theorem annular_hit (vac : VacuumField domain (target p)) {Y : ℝ → Plane}
    (cy : ContDiff ℝ 1 Y) (my : ∀ t, Y t ∈ strip s.d)
    (launch : ∀ t, s.d.chart.C (Y t) ∈ range s.d.Z)
    (rot : ∀ t, s.d.chart.R (Y t) = Y (t+s.d.Ω))
    (pos : ∀ t, 0 < (deriv Y t).1) {a : ℝ} (la : s.Launched a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ B in fields (target p) s.region,
      s.Around B a → s.Dynamics B →
      ∀ Z : ℝ → Plane, ContDiff ℝ 2 Z → (∀ t, Z (t+2*π) = Z t + ((2*π,0):Plane)) →
        (∀ t, 0 < deriv (fun u => (Z u).1) t) →
        (∀ t, dist (Z t) (Y t) ≤ δ ∧ dist (deriv Z t) (deriv Y t) ≤ δ) →
        (∀ t, Z t ∈ band s.f s.r) ∧ ∃ t u, s.lift B (Z t) = Z u := by
  obtain ⟨r,pr,le,maps⟩ := la.2
  obtain ⟨δ,pδ,ev⟩ := s.cone_near vac cy my launch rot pos pr
  refine ⟨δ,pδ,?_⟩
  filter_upwards [ev] with B hb ann dyn Z cz dz pz near
  let W := s.lift B ∘ Z
  have dw (t) : W (t+2*π) = W t + ((2*π,0):Plane) := by
    rw [show W = s.lift B ∘ Z from rfl,Function.comp_apply,dz]
    exact dyn.2.2.1 _
  have fixed (t) (ht : t ∈ Icc (0:ℝ) (2*π)) :=
    hb t ht _ _ (near t).1 (near t).2
  have images : ∀ t, Z t ∈ band s.f r ∧ W t ∈ band s.f r := by
    apply all_angles
    · intro t
      simp [dz,dw,band,s.pf (Z t).1,s.pf (W t).1]
    exact fun t ht => ⟨(fixed t ht).1,(fixed t ht).2.1⟩
  have big (t) : Z t ∈ band s.f s.r :=
    lt_of_lt_of_le (show |(Z t).2-s.f (Z t).1| < r from (images t).1) le
  refine ⟨big,s.swept_intersection ann dyn le maps cz dz (fun t => (images t).1) pz
    (fun t => (images t).2) ?_⟩
  change ∀ t, 0 < deriv (fun u => (W u).1) t
  apply all_angles
  · intro t
    change (0 < deriv (fun u => (W u).1) (t + 2*π)) = (0 < deriv (fun u => (W u).1) t)
    rw [deriv,deriv,← fderiv_comp_add_right]
    simp only [dw,Prod.fst_add,fderiv_add_const]
  intro t ht
  have d := (dyn.2.2.2.1 _ (big t)).2.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (cz.differentiable (by norm_num) t).hasDerivAt
  have k := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t d
  exact k.deriv.symm ▸ (fixed t ht).2.2

theorem annular_intersection (vac : VacuumField domain (target p))
    {H I : ℝ → ℝ} (ah : AnalyticOnNhd ℝ H univ) (ai : AnalyticOnNhd ℝ I univ)
    (pi : Function.Periodic I (2*π)) (low : ∀ t, deriv H t ∈ Icc (1/4:ℝ) 3)
    (my : ∀ t, (H t,I t) ∈ strip s.d)
    (launch : ∀ t, s.d.chart.C (H t,I t) ∈ range s.d.Z)
    (rot : ∀ t, s.d.chart.R (H t,I t) = (H (t+s.d.Ω),I (t+s.d.Ω)))
    {a : ℝ} (la : s.Launched a) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ᶠ B in fields (target p) s.region,
      s.Around B a → s.Dynamics B → HitBound (s.lift B) H I δ L := by
  let Y := fun t => (H t,I t)
  have ay : AnalyticOnNhd ℝ Y univ := fun t _ => (ah t trivial).prod (ai t trivial)
  have der (t) : deriv Y t = (deriv H t,deriv I t) :=
    ((ah t trivial).differentiableAt.hasDerivAt.prodMk
      (ai t trivial).differentiableAt.hasDerivAt).deriv
  obtain ⟨δ,pδ,ev⟩ := s.annular_hit vac ay.contDiff my launch rot
    (fun t => by rw [der]; exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (low t).1) la
  obtain ⟨N,high⟩ := height_bound ai pi
  have pn := (abs_nonneg _).trans (high 0)
  refine ⟨min δ (1/8),(N+1)/(1/8),by positivity,by positivity,?_⟩
  filter_upwards [ev] with B hit ann dyn P X agree an re per close
  obtain ⟨cz,dz,_⟩ := trace_regular (fun t => (an t).differentiableAt) an per
  have near := trace_close an per close
  obtain ⟨lo,up⟩ := trace_bounds an per close low high (min_le_right _ _)
  obtain ⟨mz,meet⟩ := hit ann dyn _ cz dz (fun t => lt_of_lt_of_le (by norm_num) (lo t))
    (fun t => by
      rw [der]
      exact ⟨(near t).1.trans (min_le_left _ _),(near t).2.trans (min_le_left _ _)⟩)
  have diff := cz.differentiable (by norm_num)
  refine hit_trace (H := fun t => (traceReal X t).1) (I := fun t => (traceReal X t).2)
    diff.fst diff.snd (fun t => congrArg Prod.fst (dz t))
    (fun t => by simpa using congrArg Prod.snd (dz t)) ?_ (by norm_num) (by positivity)
    lo up (fun t => (re t).embed) agree meet
  intro t
  have h := s.ins (mz t)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,left,right,_⟩ := s.d.polar
  simp only [strip,left,right,mem_ofPred_eq,mem_Ioo] at h
  exact ⟨h.1.le,h.2.le⟩


/-- The unperturbed conjugacy serves as a common analytic trial. Its own
invariance is used only for the reference field. -/
theorem annular_trial (vac : VacuumField domain (target p))
    {a : ℝ} (la : s.Launched a) :
    ∃ (H I : ℝ → ℝ) (α δ L : ℝ), AnalyticOnNhd ℝ H univ ∧ AnalyticOnNhd ℝ I univ ∧
      (∀ t, H (t+2*π) = H t + 2*π) ∧ Function.Periodic I (2*π) ∧
      (∀ t, deriv H t ∈ Icc (1/2:ℝ) (3/2)) ∧ (∀ t, I t = s.f (H t)) ∧
      (∀ t, s.d.chart.C (H t,I t) = s.d.Z (t+α)) ∧
      (∀ t, s.d.chart.R (H t,I t) = (H (t+s.d.Ω),I (t+s.d.Ω))) ∧
      0 < δ ∧ 0 ≤ L ∧ ∀ᶠ B in fields (target p) s.region,
        s.Around B a → s.Dynamics B → HitBound (s.lift B) H I δ L := by
  obtain ⟨_,_,_,_,g,α,ins,rot,phase,an⟩ := phased s.d
  have ah : AnalyticOnNhd ℝ (fun t => g.H t) univ := fun t _ => analyticAt_fst.comp (an t trivial)
  have ai : AnalyticOnNhd ℝ (fun t => (g.X t).2) univ := fun t _ => analyticAt_snd.comp (an t trivial)
  have per : Function.Periodic (fun t => (g.X t).2) (2*π) := by
    intro t
    simp [InvariantGraph.X,g.periodic t]
  have launch (t) : s.d.chart.C (g.X t) ∈ range s.d.Z := ⟨_,(phase t).symm⟩
  have low (t) : deriv (fun u => g.H u) t ∈ Icc (1/4:ℝ) 3 :=
    ⟨(by norm_num : (1/4:ℝ) ≤ 1/2).trans (g.slope t).1,
      (g.slope t).2.trans (by norm_num)⟩
  obtain ⟨δ,L,pδ,pL,hit⟩ := s.annular_intersection vac ah ai per low ins launch rot la
  exact ⟨_,_,α,δ,L,ah,ai,g.degree,per,g.slope,
    fun t => (profile s.d s.rad s.pf s.eq s.ins).2 _ (ins t) (launch t),
    phase,rot,pδ,pL,hit⟩

end InteriorSeed

end Persist
end PlasmaLean.Circular.Construction.Flow
