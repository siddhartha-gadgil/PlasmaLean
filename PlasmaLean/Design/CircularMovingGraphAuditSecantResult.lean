/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantPair
public import PlasmaLean.Design.CircularMovingGraphAuditSlopeFull
public import PlasmaLean.Design.CircularMovingAverage

/-! # Curvature and momentum in the moving-sheet secant lemma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open SecantAudit

variable {t m M β D C r R f x y : ℝ} {S T : MetricSheet t m M β}

/-- The secant is evaluated using the mean of the curvature of the left
Hamiltonian at zero relative momentum, at the actual pressure jump t. -/
theorem xsecant (p : S.QuadraticPair T D C r R f x y)
    (pm : 0 < m) (pM : 0 < M) (width : x-y ≤ D) (close : |y-f| ≤ D) :
    0 < qmean S ∧ 1/qmean S ∈ Icc r R ∧
      |(theta T f - theta S f)/(x-y) + 1/qmean S| ≤ C*D :=
  period p.prepared pm pM width close

/-- Restoring the common middle period also identifies the pointwise
momentum of every solution on the common positive branch. -/
theorem relative_momentum (p : Accurate S.relative f D C)
    (pm : 0 < m) (pM : 0 < M) :
    S.absolute.AnalyticPeriod f (theta S f) ∧ S.absolute.period f = theta S f ∧
    ∀ (b : ℝ) (g : TiltGraph (S.g.H t) (S.g.V t) (1/2) 2 f b),
      (∀ z, (z,g.mom z) ∈ S.U.S) → b = theta S f ∧ ∀ z,
        |(g.mom z - fderiv ℝ S.F z (1,0)) - (theta S f - β)| ≤ C*D^2 := by
  obtain ⟨k,ins,af,aa,err⟩ := p
  let h := S.aff.unshift (H := S.g.H t) (V := S.g.V t) k
  have e : S.absolute.AnalyticPeriod f (theta S f) :=
    ⟨h,S.aff.unshift_inside S.U k ins,
      S.aff.unshift_analytic (H := S.g.H t) (V := S.g.V t) k af aa⟩
  refine ⟨e,S.absolute.period_eq pm pM (S.absolute.of_analytic e),?_⟩
  intro b g hg
  have curv := S.relative.U.comparison (X := k) (Y := S.aff.shift g) ins
    (S.aff.shift_inside S.U g hg)
  obtain ⟨eb,_,ek,_⟩ := equal_slope k (S.aff.shift g) (by norm_num) pm pM curv rfl
  refine ⟨sub_eq_iff_eq_add.mp eb,?_⟩
  intro z
  have me := congrFun ek z
  change fderiv ℝ (g.F - S.F) z (1,0) = k.mom z at me
  rw [fderiv_sub ((g.cf.differentiable one_ne_zero) z)
    (((S.aff.an z (mem_univ _))).differentiableAt)] at me
  change fderiv ℝ g.F z (1,0) - fderiv ℝ S.F z (1,0) = k.mom z at me
  rw [theta,add_sub_cancel_right]
  change |(fderiv ℝ g.F z (1,0) - fderiv ℝ S.F z (1,0)) - S.relative.period f| ≤ C*D^2
  rw [me]
  exact err z

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
