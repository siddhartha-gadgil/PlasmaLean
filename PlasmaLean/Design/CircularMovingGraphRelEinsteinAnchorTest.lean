/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorDefect

/-! # Certifying nearby surfaces from holomorphic residual bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {t m M β : ℝ} {S T : MetricSheet t m M β}
    {q : Plan} {x y D A B J Q f C r R : ℝ}

theorem Defect.compatible (d : Defect S T q x y D A B J Q)
    (ms : S.g.ShiftMargin t q.r S.r S.F) (mt : T.g.ShiftMargin t q.r T.r T.F) :
    d.pair.setup.Compatible 1 S.relative.U ∧
    d.pair.setup.Compatible (1+(x-y)/D) T.relative.U := by
  have pos := div_pos (sub_pos.mpr d.lt) d.pd
  refine ⟨S.compatible rfl ?_ ?_ ms,T.compatible rfl ?_ ?_ mt⟩
  all_goals
    funext z v
    simp only [GaugePair.setup,flatSetup,pencilField,Defect.pair,Complex.ofReal_add,
      Complex.ofReal_one,pencil_one,pencil_next pos,MetricSheet.H,MetricSheet.V]

def Test (S T : MetricSheet t m M β) (D C r R f x y : ℝ) :=
  ∃ (q : Plan) (A B J Q : ℝ) (d : Defect S T q x y D A B J Q) (w : Newton.Allowed q f),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    d.pair.setup.Tube f ∧ S.g.ShiftMargin t q.r S.r S.F ∧ T.g.ShiftMargin t q.r T.r T.F

theorem Test.surface (h : Test S T D C r R f x y) :
    SurfacePair D C r R f x y S.relative T.relative := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,tube,ms,mt⟩ := h
  exact ⟨q,A,B,J,Q,d.pair,w,pq,lo,hi,he,hv,cost,tube,d.compatible ms mt⟩

/-- Compatibility with the small-pressure route, preserving its actual
iteration and tube. Only the restriction of the twist to real angles is
needed for the mean. -/
theorem from_drop (d : S.Comparison T q x y D A B J Q) :
    ∃ h : Defect S T q x y D A B J Q, h.pair.setup = d.pair.setup := by
  have ps : 0 < q.s := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have eq (p : Plane) : curvature S (p.1,p.2) = S.twistCoef (p.1,p.2) :=
    (S.coefficients (d.left _ (by simp [Newton.strip,ps]))).2.2.2
  refine ⟨⟨d.radius,d.lt,d.pd,d.pair.dy,d.pair.dx,?_,?_,fun v hv =>
    ⟨d.pair.hy v hv,d.pair.hd v hv⟩,fun v hv =>
    ⟨d.pair.vy v hv,d.pair.vd v hv⟩,d.pair.qd⟩,rfl⟩
  · rw [funext eq]
    exact d.continuous
  rw [← d.average]
  have same (x y : ℝ) : curvature S (x,y) = S.twistCoef (x,y) := eq (x,y)
  simp only [mean,coeff2,Newton.row,coeff1,same]

theorem of_prepared (h : S.PreparedPair T D C r R f x y) :
    Test S T D C r R f x y := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,tube,ms,mt⟩ := h
  obtain ⟨e,eq⟩ := from_drop d
  exact ⟨q,A,B,J,Q,e,w,pq,lo,hi,he,hv,cost,by rwa [eq],ms,mt⟩


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
