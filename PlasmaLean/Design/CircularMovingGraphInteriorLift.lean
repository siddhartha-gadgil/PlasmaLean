/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorLaunch

/-! # Joint first derivative convergence of lifted return maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  (d : SectionWitness F R z ι)

private theorem lifted_c1 {α : Type*} {l : Filter α} {Q : α → Plane → Plane}
    {P D : Plane → Plane} {x : α → Plane} {q : Plane}
    (out : d.chart.R q ∈ strip d) (cr : AnalyticAt ℝ d.chart.R q)
    (a : AnalyticAt ℝ d.chart.C q) (b : AnalyticAt ℝ D (P (d.chart.C q)))
    (inv : ∀ᶠ z in 𝓝 (P (d.chart.C q)), d.chart.C (D z) = z)
    (e : D ∘ P ∘ d.chart.C =ᶠ[𝓝 q] d.chart.R)
    (dp : DifferentiableAt ℝ P (d.chart.C q))
    (tx : Tendsto x l (𝓝 q)) (an : ∀ᶠ i in l, AnalyticAt ℝ (Q i) (d.chart.C (x i)))
    (tv : Tendsto (fun i => Q i (d.chart.C (x i))) l (𝓝 (P (d.chart.C q))))
    (td : Tendsto (fun i => fderiv ℝ (Q i) (d.chart.C (x i))) l (𝓝 (fderiv ℝ P (d.chart.C q)))) :
    Tendsto (fun i => lifted d (Q i) (x i)) l (𝓝 (d.chart.R q)) ∧
    Tendsto (fun i => fderiv ℝ (lifted d (Q i)) (x i)) l (𝓝 (fderiv ℝ d.chart.R q)) := by
  have eq : D (P (d.chart.C q)) = d.chart.R q := e.self_of_nhds
  have mem := b.continuousAt.tendsto.comp tv
  rw [eq] at mem
  have near := mem.dist (cr.continuousAt.tendsto.comp tx)
  rw [dist_self] at near
  have ev : ∀ᶠ i in l, lifted d (Q i) =ᶠ[𝓝 (x i)] D ∘ Q i ∘ d.chart.C := by
    filter_upwards [tx.eventually a.eventually_analyticAt,an,tv.eventually b.eventually_analyticAt,
      tv.eventually (eventually_eventually_nhds.mpr inv),near.eventually (gt_mem_nhds one_pos),
      mem.eventually ((strip_open d).mem_nhds out),
      tx.eventually (cr.eventually_analyticAt.mono fun _ h => h.continuousAt)] with i ai qi bi hi mi wi ri
    have ci := qi.continuousAt.comp ai.continuousAt
    have cd := bi.continuousAt.comp (f := Q i ∘ d.chart.C) ci
    filter_upwards [ci.eventually hi,cd.eventually ((strip_open d).mem_nhds wi),
      (cd.dist ri).eventually (gt_mem_nhds mi)] with y h w m
    exact lifted_eq d ⟨w,h,m⟩
  refine ⟨mem.congr' (ev.mono fun _ h => h.self_of_nhds.symm),?_⟩
  have ca := (a.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero
  have cb := (b.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero
  have comp : Continuous (fun z : (Plane →L[ℝ] Plane) × (Plane →L[ℝ] Plane) ×
      (Plane →L[ℝ] Plane) => z.1.comp (z.2.1.comp z.2.2)) := by fun_prop
  have deriv := comp.continuousAt.tendsto.comp ((cb.tendsto.comp tv).prodMk_nhds
    (td.prodMk_nhds (ca.tendsto.comp tx)))
  rw [← e.fderiv_eq,fderiv_comp (f := P ∘ d.chart.C) q b.differentiableAt (dp.comp q a.differentiableAt),
    fderiv_comp _ dp a.differentiableAt]
  apply deriv.congr'
  filter_upwards [ev,tx.eventually a.eventually_analyticAt,an,tv.eventually b.eventually_analyticAt]
    with i h ai qi bi
  rw [h.fderiv_eq,fderiv_comp (f := Q i ∘ d.chart.C) (x i) bi.differentiableAt (qi.differentiableAt.comp _ ai.differentiableAt),
    fderiv_comp _ qi.differentiableAt ai.differentiableAt]
  rfl

/-- The lifted first return and its differential converge jointly when both
the vacuum field and launch point vary near the reference section. -/
theorem return_lift_c1 {V : Set Space} (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain)
    (vac : VacuumField domain (target p)) (ov : IsOpen V) (cov : range (torusMap R z) ⊆ V)
    {q : Plane} (hq : q ∈ strip d) (out : d.chart.R q ∈ strip d)
    (mem : d.chart.C q ∈ range d.Z) :
    let l := fields (target p) V ×ˢ 𝓝 q
    Tendsto (fun i => lifted d (back i.1 (2*π)) i.2) l (𝓝 (d.chart.R q)) ∧
    Tendsto (fun i => fderiv ℝ (lifted d (back i.1 (2*π))) i.2) l (𝓝 (fderiv ℝ d.chart.R q)) := by
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  obtain ⟨a,_,r,_⟩ := chart q hq
  obtain ⟨b,det,_⟩ := chart _ out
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
  exact lifted_c1 d out r a ad right eq db tx (ev.mono fun _ e => e.2) tv td

end Persist
end PlasmaLean.Circular.Construction.Flow
