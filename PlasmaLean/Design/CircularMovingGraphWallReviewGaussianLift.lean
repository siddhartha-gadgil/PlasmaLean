/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianZone

/-! # Transporting a compact normal-coordinate function into physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {i : CurvedFace} {N : Set Space} {d : ℝ} {u : BoxPoint → ℝ}

open scoped Classical in
def transplant (i : CurvedFace) (d : ℝ) (u : BoxPoint → ℝ) (x : Space) :=
  if e : ∃ p : BoxPoint, |p.1| < 2*d ∧ i.tube p = x then u e.choose else 0

theorem Zone.local_value (h : Zone i N d) (per : ∀ t, Periodic (fun q => u (t,q)))
    (p : BoxPoint) (small : |p.1| < 2*d) :
    transplant i d u (i.tube p) = u p := by
  have e : ∃ z : BoxPoint, |z.1| < 2*d ∧ i.tube z = i.tube p := ⟨p,small,rfl⟩
  rw [transplant,dite_eq_left e]
  obtain ⟨a,b⟩ := h.separate _ _ e.choose_spec.1 small _ _ e.choose_spec.2
  change u (e.choose.1,e.choose.2) = u (p.1,p.2)
  rw [a]
  exact i.descends (v := fun q => u (p.1,q)) (per p.1).first (per p.1).second _ _ b

theorem Zone.support (_h : Zone i N d)
    (van : ∀ p : BoxPoint, d ≤ |p.1| → u p = 0) :
    tsupport (transplant i d u) ⊆ i.tube '' cellBand d := by
  have cp := (compact_cellBand d).image (i.tube_analytic i.normal_analytic).continuous
  refine closure_minimal ?_ cp.isClosed
  intro x hx
  by_cases e : ∃ p : BoxPoint, |p.1| < 2*d ∧ i.tube p = x
  · have s : |e.choose.1| < d := by
      by_contra! k
      exact hx (by rw [transplant,dite_eq_left e,van _ k])
    obtain ⟨q,hq,r⟩ := i.tube_cell e.choose.1 e.choose.2
    exact ⟨(e.choose.1,q),⟨abs_le.mp s.le,hq⟩,r.trans e.choose_spec.2⟩
  exact False.elim (hx (by rw [transplant,dite_eq_right e]))

theorem Zone.regular (h : Zone i N d) (c : ContDiff ℝ ∞ u)
    (per : ∀ t, Periodic (fun q => u (t,q))) (van : ∀ p : BoxPoint, d ≤ |p.1| → u p = 0) :
    ContDiff ℝ ∞ (transplant i d u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases e : x ∈ i.tube '' cellBand d
  · obtain ⟨D,an,q⟩ := h.inverse _ e
    apply (c.contDiffAt.comp x an.contDiffAt).congr_of_eventuallyEq
    filter_upwards [q] with y hy
    exact (congrArg (transplant i d u) hy.2.symm).trans (h.local_value per _ hy.1)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
    (fun p => e (h.support van p)))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
