/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistWeight

/-! # Positive periodic density in the lifted chart -/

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


def orient := (fderiv ℝ d.chart.C (0,3)).det

def area (B : Space → Space) (q : Plane) :=
  orient d * (fluxWeight B (d.chart.C q) * (fderiv ℝ d.chart.C q).det)

theorem area_periodic (B : Space → Space) : Function.Periodic (area d B) ((2*π,0) : Plane) := by
  intro q
  unfold area
  rw [(chart_periodic d q).1,← fderiv_comp_add_right,
    show (fun x => d.chart.C (x+((2*π,0) : Plane))) = d.chart.C from
      funext fun x => (chart_periodic d x).1]

theorem area_regular {B : Space → Space} (vac : VacuumField V B) {q : Plane}
    (hq : q ∈ strip d) (mem : point (0,d.chart.C q) ∈ V) (pos : 0 < fluxWeight B (d.chart.C q)) :
    AnalyticAt ℝ (area d B) q ∧ 0 < area d B q := by
  obtain ⟨_,_,_,_,ok⟩ := signed_chart d
  have an := (ok q hq).1
  refine ⟨analyticAt_const.mul (((flux_analytic vac mem).comp an).mul (analytic_det an)),?_⟩
  let D := fun y => (fderiv ℝ d.chart.C y).det
  have cv : Convex ℝ (strip d) := by
    rw [show strip d = univ ×ˢ Ioo d.chart.lo d.chart.hi by ext; simp [strip] ]
    exact convex_univ.prod (convex_Ioo _ _)
  have cd : ContinuousOn D (strip d) := fun y hy =>
    (analytic_det (ok y hy).1).continuousAt.continuousWithinAt
  have base : ((0,3) : Plane) ∈ strip d := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,_⟩ := d.polar
    norm_num [strip,lo,hi]
  have same : 0 < D (0,3) * D q := by
    rcases (ok _ base).2.1.lt_or_gt with a|a <;> rcases (ok _ hq).2.1.lt_or_gt with b|b
    · exact mul_pos_of_neg_of_neg a b
    · obtain ⟨y,hy,eq⟩ := cv.isPreconnected.intermediate_value base hq cd ⟨a.le,b.le⟩
      exact ((ok _ hy).2.1 eq).elim
    · obtain ⟨y,hy,eq⟩ := cv.isPreconnected.intermediate_value hq base cd ⟨b.le,a.le⟩
      exact ((ok _ hy).2.1 eq).elim
    · exact mul_pos a b
  unfold area
  rw [mul_left_comm]
  exact mul_pos pos same

end Persist

end PlasmaLean.Circular.Construction.Flow
