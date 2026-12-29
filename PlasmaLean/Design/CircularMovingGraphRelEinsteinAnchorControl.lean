/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorTrace

/-! # Simultaneous control of the selected period and its winding label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {t m M β f x y D C r R E : ℝ} {S T : MetricSheet t m M β}

/-- Secant test with a budget for the change of angular coordinates.
The chart error and pressure estimates use the very same iteration. -/
def Controlled (S T : MetricSheet t m M β) (D C r R E f x y : ℝ) :=
  ∃ X Y k : ℝ, 0 < k ∧ X-Y = k*(x-y) ∧ |Y-f| ≤ k*D ∧
  ∃ (q : Plan) (A B J Q : ℝ) (d : Defect S T q X Y (k*D) A B J Q) (w : Newton.Allowed q f),
    0 < Q ∧ r ≤ 1/Q*k ∧ 1/Q*k ≤ R ∧ 81*A*(k*D)^2 ≤ q.e ∧
    81*B*(k*D)^2+6*(k*D) ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * (k*D)^2 ≤ C*D^2 ∧
    d.pair.setup.Tube f ∧ S.g.ShiftMargin t q.r S.r S.F ∧ T.g.ShiftMargin t q.r T.r T.F ∧
    total q.run.budget ≤ E

theorem Controlled.secant (h : Controlled S T D C r R E f x y) :
    Secant S T D C r R f x y := by
  obtain ⟨X,Y,k,pk,eq,near,q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,tube,ms,mt,_⟩ := h
  exact ⟨X,Y,k,pk,eq,near,q,A,B,J,Q,d,w,pq,(div_le_iff₀ pk).mpr lo,(le_div_iff₀ pk).mpr hi,
    he,hv,by rwa [show C/k^2 * (k*D)^2 = C*D^2 by field_simp],tube,ms,mt⟩

theorem Controlled.zero (h : Controlled S T D C r R E f x y) (pm : 0 < m) (pM : 0 < M)
    (per : S.relative.period f = -β) :
    Lifted S.absolute f 0 E := by
  obtain ⟨X,Y,k,_,_,near,q,A,B,J,Q,d,w,_,_,_,he,hv,_,tube,ms,mt,small⟩ := h
  obtain ⟨G,init,st,up⟩ := Setup.iterate ((d.pair.bounds near).initial he hv) (tube.prepared w)
  have seq : d.pair.setup.Sequence w G := ⟨init,st,up⟩
  have ins : ((1:ℝ):ℂ) ∈ ball (0:ℂ) q.ρ := by rw [d.radius]; norm_num [mem_ball]
  have corr := corrected_period seq rfl ins (S := S.relative) (d.compatible ms mt).1 small pm pM
  rw [per] at corr
  obtain ⟨g,inside,af,aa,label⟩ := corr
  obtain ⟨u,v⟩ := S.aff.unshift_analytic (H := S.g.H t) (V := S.g.V t) g af aa
  have solution : Lifted S.absolute f (-β+β) E :=
    ⟨S.aff.unshift g,S.aff.unshift_inside S.U g inside,u,v,label⟩
  rwa [neg_add_cancel] at solution


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
