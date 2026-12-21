/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTransfer
public import PlasmaLean.Design.CircularPersistSign

/-! # Local persistence along the lifted section curve -/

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

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} (d : SectionWitness F R z ι)

def strip := {q : Plane | q.2 ∈ Ioo d.chart.lo d.chart.hi}

theorem strip_open : IsOpen (strip d) := isOpen_Ioo.preimage continuous_snd

theorem local_transfer (h : IrrationalTorus p R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (ov : IsOpen V) (cov : range (torusMap R z) ⊆ V)
    {q : Plane} (hq : q ∈ strip d) (out : d.chart.R q ∈ strip d)
    (mem : d.chart.C q ∈ range d.Z)
    (a : AnalyticAt ℝ d.chart.C q) (b : AnalyticAt ℝ d.chart.C (d.chart.R q))
    (det : (fderiv ℝ d.chart.C (d.chart.R q)).det ≠ 0) (r : AnalyticAt ℝ d.chart.R q)
    {σ c : ℝ} (tw : c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) :
    ∀ᶠ w in fields (target p) V ×ˢ 𝓝 q,
      w.2 ∈ strip d ∧ Travels V w.1 (2*π) (d.chart.C w.2) ∧
      LocalTwist (strip d) d.chart.C d.chart.R (back w.1 (2*π)) σ c w.2 := by
  obtain ⟨x,hx⟩ := mem
  have launch : d.chart.C q ∈ F.LaunchDomain := hx ▸ inside x
  have path := seed_path F launch
  have o := orbit d h inside x
  rw [hx] at o
  let l := fields (target p) V ×ˢ 𝓝 q
  have tx : Tendsto Prod.snd l (𝓝 q) := tendsto_snd
  have ti : Tendsto Prod.fst l (fields (target p) V) := tendsto_fst
  have val : TendstoUniformlyOn Prod.fst (target p) l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_val e h)
  have der : TendstoUniformlyOn (fun z => fderiv ℝ z.1) (fderiv ℝ (target p)) l V :=
    Metric.tendstoUniformlyOn_iff.mpr fun e h =>
      ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_der e h)
  obtain ⟨ev,tv,td⟩ := joint two_pi_pos.le path vac ov
    (fun t ht => h.in_domain (o t ht).1) (fun t ht => cov (o t ht).1)
    (fun t ht => (o t ht).2) (ti.eventually fields_vac) val der (a.continuousAt.tendsto.comp tx)
  have sb := seed_back F launch
  have act : back (target p) (2*π) ∘ d.chart.C =ᶠ[𝓝 q] d.chart.C ∘ d.chart.R := by
    filter_upwards [a.continuousAt.tendsto.eventually sb,(strip_open d).mem_nhds hq] with u eu hu
    exact eu.trans (d.chart.action _ _ (Ioo_subset_Icc_self hu))
  have e0 : back (target p) (2*π) (d.chart.C q) = d.chart.C (d.chart.R q) :=
    act.self_of_nhds
  obtain ⟨D,ad,left,right⟩ := inverse_chart b det
  have eq : D ∘ back (target p) (2*π) ∘ d.chart.C =ᶠ[𝓝 q] d.chart.R := by
    filter_upwards [act,r.continuousAt.tendsto.eventually left] with y ey ly
    exact (congrArg D ey).trans ly
  rw [← e0] at ad right
  have db := (F.return_analytic _ launch).differentiableAt.congr_of_eventuallyEq sb
  have tr := transfer ((strip_open d).mem_nhds out) a ad right eq db tw tx
    (ev.mono fun _ e => e.2) tv td
  filter_upwards [tx.eventually ((strip_open d).mem_nhds hq),ev,tr] with i hi ei ti'
  exact ⟨hi,ei.1,ti'⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
