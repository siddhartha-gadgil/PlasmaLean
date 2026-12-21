/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistDepend
public import PlasmaLean.Design.CircularPersistExtend
public import PlasmaLean.Design.CircularPersistAnalytic

/-! # Identification of the limiting first derivative by the constant family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {ι : Type*} {l : Filter ι} {B : ι → Space → Space} {B₀ : Space → Space}
  {U V : Set Space} {y : ℝ → Plane} {T : ℝ}

theorem joint (pt : 0 ≤ T) {a : Plane} (path : Path B₀ T a y) (v₀ : VacuumField U B₀)
    (ov : IsOpen V) (mu : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ U)
    (mv : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ V)
    (pos : ∀ t ∈ Icc (-T) T, 0 < angular t (B₀ (point (t,y t))))
    (vac : ∀ᶠ i in l, VacuumField V (B i)) (val : TendstoUniformlyOn B B₀ l V)
    (der : TendstoUniformlyOn (fun i => fderiv ℝ (B i)) (fderiv ℝ B₀) l V)
    {z : ι → Plane} (hz : Tendsto z l (𝓝 a)) :
    (∀ᶠ i in l, Travels V (B i) T (z i) ∧ AnalyticAt ℝ (back (B i) T) (z i)) ∧
    Tendsto (fun i => back (B i) T (z i)) l (𝓝 (back B₀ T a)) ∧
    Tendsto (fun i => fderiv ℝ (back (B i) T) (z i)) l (𝓝 (fderiv ℝ (back B₀ T) a)) := by
  let v := fun t => speedOf B₀ t (y t)
  have d (t) (ht : t ∈ Icc (-T) T) : HasDerivAt y (v t) t := (path.2 t ht).1
  have cv : ContinuousOn v (Icc (-T) T) := by
    intro t ht
    exact ((path.2 t ht).2.continuousAt.comp (f := fun s => (s,y s))
      (continuousAt_id.prodMk (d t ht).continuousAt)).continuousWithinAt
  obtain ⟨Y,cY,eq,dY⟩ := extend_path pt d cv
  have e0 : Y 0 = a := (eq (show (0:ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr pt,pt⟩)).trans path.1
  have sy (t) (_ : t ∈ Icc (-T) T) := cY.contDiffAt (x := t)
  have dy (t) (ht : t ∈ Icc (-T) T) : HasDerivAt Y (speedOf B₀ t (Y t)) t := by
    rw [eq ht]
    exact dY t ht
  have u (t) (ht : t ∈ Icc (-T) T) : point (t,Y t) ∈ U := by rw [eq ht]; exact mu t ht
  have m (t) (ht : t ∈ Icc (-T) T) : point (t,Y t) ∈ V := by rw [eq ht]; exact mv t ht
  have p (t) (ht : t ∈ Icc (-T) T) : 0 < angular t (B₀ (point (t,Y t))) := by
    rw [eq ht]; exact pos t ht
  have n := (near_speed sy v₀ ov u m p vac val der).1
  obtain ⟨J,j0,dj⟩ := FlowVariation.fundamental pt n.cont
  obtain ⟨ev,r,s⟩ := dependence pt sy dy v₀ ov u m p vac val der
    (show Tendsto z l (𝓝 (Y 0)) by rwa [e0]) j0 dj
  have c {E : Type} [MetricSpace E] (f : Space → E) :
      TendstoUniformlyOn (fun _ : Unit => f) f (pure ()) U :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε pe =>
      Eventually.of_forall fun _ _ _ => by simpa using pe
  obtain ⟨_,_,q⟩ := dependence pt sy dy v₀ v₀.isOpen u u p
    (Eventually.of_forall fun _ => v₀) (c B₀) (c (fderiv ℝ B₀))
    (tendsto_const_nhds (x := Y 0)) j0 dj
  rw [e0] at q
  have e : fderiv ℝ (back B₀ T) a = J T := tendsto_nhds_unique tendsto_const_nhds q
  rw [e,path.back_eq pt,← eq (right_mem_Icc.mpr (neg_le_self pt))]
  refine ⟨?_,r,s⟩
  filter_upwards [ev,vac] with i h vi
  exact ⟨h.self_of_nhds,endpoint_analytic vi pt h⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
