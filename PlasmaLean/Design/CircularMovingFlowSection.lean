/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowLaunch
public import PlasmaLean.Design.CircularMovingRuns

/-! # Common travel charts above central section labels -/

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


open Travel

theorem section_flow {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (d : SectionWitness F R z ι) (h : IrrationalTorus p R z ι)
    (inside : ∀ x, d.Z x ∈ F.LaunchDomain) (vac : VacuumField domain (target p))
    {δ : ℝ} (pd : 0 < δ) {L : Set Input} (compact : IsCompact L)
    (tim : ∀ q ∈ L, |q.1| ≤ π) (ins : ∀ q ∈ L, q.2 ∈ strip d)
    (launch : ∀ q ∈ L, d.chart.C q.2 ∈ range d.Z) :
    let S := range (torusMap R z)
    ∃ r M ε : ℝ, 0 < r ∧ 0 < M ∧ 0 < ε ∧ ∀ V, VacuumField (thickening δ S) V →
      (∀ y ∈ thickening δ S, ‖V y-target p y‖ ≤ ε ∧
        ‖fderiv ℝ V y-fderiv ℝ (target p) y‖ ≤ ε) →
      let O := thickening r (emb '' L)
      SweepChart O M (vector (travelChart d V)) ∧ SweepChart O M (vector (V ∘ travelChart d V)) := by
  intro S
  have cp : IsCompact S := h.2.2.2.2.1.periodicTorus.isCompact_range_torusMap
  obtain ⟨u,pu,sub⟩ := cp.exists_thickening_subset_open vac.isOpen h.in_domain
  let s := min u δ
  have ps : 0 < s := lt_min pu pd
  have w := vac.mono isOpen_thickening ((thickening_mono (min_le_left u δ) _).trans sub)
  obtain ⟨K,ρ,ε,ck,pρ,pe,inc,pos,run⟩ := section_runs d h inside vac ps
  let f : Input → Input := fun q => (q.1,d.chart.C q.2)
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have af : AnalyticOnNhd ℝ f L := fun q hq => analyticAt_fst.prod ((chart _ (ins q hq)).1.comp analyticAt_snd)
  obtain ⟨r,M,τ,pr,pm,pt,out⟩ := flow_charts ck ps w inc pos compact af (lt_min pρ pi_pos)
  refine ⟨r,M,min ε τ,pr,pm,by positivity,?_⟩
  intro V v small
  have su : thickening s S ⊆ thickening δ S := thickening_mono (min_le_right _ _) _
  have vv := v.mono isOpen_thickening su
  have k := run V vv fun y hy => ⟨(small y (su hy)).1.trans (min_le_left _ _),
    (small y (su hy)).2.trans (min_le_left _ _)⟩
  apply out V vv (fun y hy => (small y (su hy)).1.trans (min_le_right _ _))
  intro q hq t ht
  apply k
  · rw [mem_ball,Prod.dist_eq] at ht
    have ne : dist t.1 q.1 < π := ((max_lt_iff.mp ht).1.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at ne
    linarith [tim q hq,abs_sub_abs_le_abs_sub t.1 q.1]
  apply thickening_subset_cthickening
  rw [mem_ball,Prod.dist_eq] at ht
  exact mem_thickening_iff.mpr ⟨_,launch _ hq,((max_lt_iff.mp ht).2.trans_le (min_le_left _ _))⟩

end Persist
end PlasmaLean.Circular.Construction.Flow
