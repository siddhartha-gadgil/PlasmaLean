/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepPull

/-! # Regularity of a closed-interval angular sweep -/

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

namespace BandAction

theorem travels_open {V : Set Space} {B : Space → Space} {T : ℝ} {z : Plane}
    (pt : 0 ≤ T) (vac : VacuumField V B) (tr : Travels V B T z) :
    ∀ᶠ q in 𝓝 z, Travels V B T q := by
  obtain ⟨_,y,J,y0,_,j0,_,track⟩ := variation pt vac tr
  let v := fun t => speedOf B t (y t)
  have d (t) (ht : t ∈ Icc (-T) T) : HasDerivAt y (v t) t := (track t ht).1
  have cv : ContinuousOn v (Icc (-T) T) := by
    intro t ht
    have a := speed_analytic vac (track t ht).2.1 (track t ht).2.2.1
    exact (a.continuousAt.comp (f := fun s => (s,y s))
      (continuousAt_id.prodMk (d t ht).continuousAt)).continuousWithinAt
  obtain ⟨Y,cY,eq,dY⟩ := extend_path pt d cv
  have e0 : Y 0 = z := (eq (show (0:ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr pt,pt⟩)).trans y0
  have sy (t) (_ : t ∈ Icc (-T) T) := cY.contDiffAt (x := t)
  have dy (t) (ht : t ∈ Icc (-T) T) : HasDerivAt Y (speedOf B t (Y t)) t := by
    rw [eq ht]
    exact dY t ht
  have m (t) (ht : t ∈ Icc (-T) T) : point (t,Y t) ∈ V := by
    rw [eq ht]; exact (track t ht).2.1
  have p (t) (ht : t ∈ Icc (-T) T) : 0 < angular t (B (point (t,Y t))) := by
    rw [eq ht]; exact (track t ht).2.2.1
  have dj (t) (ht : t ∈ Icc (-T) T) :
      HasDerivAt J ((fderiv ℝ (speedOf B t) (Y t)).comp (J t)) t := by
    rw [eq ht]
    exact (track t ht).2.2.2
  have c {E : Type} [MetricSpace E] (f : Space → E) :
      TendstoUniformlyOn (fun _ : Unit => f) f (pure ()) V :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
      Eventually.of_forall fun _ _ _ => by simpa using pe
  have ev := (dependence pt sy dy vac vac.isOpen m m p
    (Eventually.of_forall fun _ => vac) (c B) (c (fderiv ℝ B))
    (tendsto_const_nhds (x := Y 0)) j0 dj).1
  rw [e0] at ev
  exact eventually_pure.mp ev

/-- Analytic dependence up to the terminal time along a smooth clock that
stays in the interval. This needs no extension of the given track. -/
theorem clocked {V : ℝ → Plane → Plane} {X : Plane → ℝ → Plane}
    {z : Plane} {T : ℝ} (pt : 0 < T)
    (family : ∀ᶠ y in 𝓝 z, X y 0 = y ∧ Picard.Tracks V (X y) (-T) T)
    {t : Plane → ℝ} {Y : Plane → Plane} {q : Plane} (e : Y q = z)
    (m : ∀ x, t x ∈ Icc (0:ℝ) T) (ct : ContDiffAt ℝ 2 t q) (cy : ContDiffAt ℝ 2 Y q) :
    ContDiffAt ℝ 2 (fun x => X (Y x) (t x)) q := by
  subst z
  let u := t q
  have hu : u ∈ Icc (-T) T := ⟨(neg_nonpos.mpr pt.le).trans (m q).1,(m q).2⟩
  have mid : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos pt,pt⟩
  have an : AnalyticAt ℝ (fun z => X z u) (Y q) := by
    rcases hu.2.eq_or_lt with he|hl
    · rw [he]
      exact Picard.endpoint mid family
    · have lt : -T < u := lt_of_lt_of_le (neg_neg_of_pos pt) (m q).1
      exact (Picard.joint mid family u ⟨lt,hl⟩).comp (f := fun z => (u,z))
        (analyticAt_const.prod analyticAt_id)
  have av : AnalyticAt ℝ (Picard.lift V) (u,X (Y q) u) :=
    analyticAt_const.prod (family.self_of_nhds.2 _ hu).2
  obtain ⟨G,ag,p⟩ := Picard.solution av
  let R (x : Plane) := (t x - u,u,X (Y x) u)
  have cr : ContDiffAt ℝ 2 R q := (ct.sub contDiffAt_const).prodMk
    (contDiffAt_const.prodMk (an.contDiffAt.comp q cy))
  have er : R q = (0,u,X (Y q) u) := by simp [R,u]
  rw [← er] at ag p
  apply (((ag.contDiffAt.comp q cr).snd)).congr_of_eventuallyEq
  filter_upwards [cy.continuousAt.eventually family,cr.continuousAt.eventually p] with x hy hp
  obtain ⟨g,zero,one,dg⟩ := hp
  have hv : t x ∈ Icc (-T) T := ⟨(neg_nonpos.mpr pt.le).trans (m x).1,(m x).2⟩
  have res := Picard.track_match hy.2 hu hv (g := g) zero dg
  exact congrArg Prod.snd (res.symm.trans one)

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
