/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistJoint

/-! # First variation of an analytic return along a single orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

theorem variation {V : Set Space} {B : Space → Space} {T : ℝ} {z : Plane}
    (pt : 0 ≤ T) (vac : VacuumField V B) (tr : Travels V B T z) :
    AnalyticAt ℝ (back B T) z ∧ ∃ (y : ℝ → Plane) (J : ℝ → Plane →L[ℝ] Plane),
      y 0 = z ∧ back B T z = y T ∧ J 0 = ContinuousLinearMap.id ℝ Plane ∧
      fderiv ℝ (back B T) z = J T ∧ ∀ t ∈ Icc (-T) T,
        HasDerivAt y (speedOf B t (y t)) t ∧ point (t,y t) ∈ V ∧
        0 < angular t (B (point (t,y t))) ∧
        HasDerivAt J ((fderiv ℝ (speedOf B t) (y t)).comp (J t)) t := by
  obtain ⟨y,y0,yT,track⟩ := tr
  let v := fun t => speedOf B t (y t)
  have d (t) (ht : t ∈ Icc (-T) T) : HasDerivAt y (v t) t := (track t ht).1
  have cv : ContinuousOn v (Icc (-T) T) := by
    intro t ht
    have a := speed_analytic vac (track t ht).2.1 (track t ht).2.2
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
    rw [eq ht]; exact (track t ht).2.2
  have c {E : Type} [MetricSpace E] (f : Space → E) :
      TendstoUniformlyOn (fun _ : Unit => f) f (pure ()) V :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
      Eventually.of_forall fun _ _ _ => by simpa using pe
  have n := (near_speed sy vac vac.isOpen m m p (Eventually.of_forall fun _ => vac)
    (c B) (c (fderiv ℝ B))).1
  obtain ⟨J,j0,dj⟩ := FlowVariation.fundamental pt n.cont
  obtain ⟨ev,_,q⟩ := dependence pt sy dy vac vac.isOpen m m p
    (Eventually.of_forall fun _ => vac) (c B) (c (fderiv ℝ B))
    (tendsto_const_nhds (x := Y 0)) j0 dj
  rw [e0] at ev q
  have e : fderiv ℝ (back B T) z = J T := tendsto_nhds_unique tendsto_const_nhds q
  exact ⟨endpoint_analytic vac pt (eventually_pure.mp ev),Y,J,e0,
    yT.trans (eq (right_mem_Icc.mpr (neg_le_self pt))).symm,j0,e,
    fun t ht => ⟨dy t ht,m t ht,p t ht,dj t ht⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist
