/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterBounds

/-! # Positive discriminants and real curvature throughout each momentum interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace OuterAudit

variable {t m M β : ℝ}

def realQ (S : MetricSheet t m M β) (z : ℝ × ℝ) (p : ℝ) :=
  S.g.Q t z (p + fderiv ℝ S.F z (1,0))

structure RealControl (S : MetricSheet t m M β) : Prop where
  center : ∀ z, (z,0) ∈ S.relative.U.S
  twist : ∀ z, S.twistCoef (embedPoint z) = (realQ S z 0 : ℂ)
  trace : ∀ z p, (z,p) ∈ S.relative.U.S →
    H S (embedPoint z) p = (S.relative.H z p : ℂ) ∧
    V S (embedPoint z) p = (S.relative.V z p : ℂ) ∧
    Q S (embedPoint z) p = (realQ S z p : ℂ)
  bend : ∀ z p, (z,p) ∈ S.relative.U.S →
    0 < S.g.disc t z (p + fderiv ℝ S.F z (1,0)) ∧
    HasDerivAt (S.relative.H z) (S.relative.V z p) p ∧
    HasDerivAt (S.relative.V z) (realQ S z p) p ∧ realQ S z p ∈ Icc m M

theorem reality {r : ℝ} {S : MetricSheet t m M β}
    (pr : 0 < r) (mc : ∀ z, 0 < S.g.c z)
    (ms : S.g.ShiftMargin t r S.r S.F) : RealControl S := by
  have zc (z) : (z,0) ∈ S.relative.U.S := by
    change (z,0+fderiv ℝ S.F z (1,0)) ∈ S.U.S
    rw [S.safe]
    exact ms z 0 (by simpa using pr.le)
  have disc (z p) (h : (z,p) ∈ S.relative.U.S) :
      0 < S.g.disc t z (p + fderiv ℝ S.F z (1,0)) := by
    change (z,p+fderiv ℝ S.F z (1,0)) ∈ S.U.S at h
    rw [S.safe] at h
    exact (sq_pos_of_pos S.pos).trans_le h
  refine ⟨zc,?_,?_,?_⟩
  · intro z
    rw [realQ,zero_add]
    exact S.twist_real z (by simpa using disc z 0 (zc z))
  · intro z p hp
    obtain ⟨a,b,c,e⟩ := S.ext z
    have root := S.f.restrict_root S.ext _ _ _ (disc z p hp)
    rw [Complex.ofReal_add] at root
    simp only [H,V,Q,realQ,MetricSheet.H,MetricSheet.V,MetricSheet.bend,MetricSheet.relative,
      ComplexMetric.relativeH,ComplexMetric.relativeV,ComplexMetric.H,ComplexMetric.V,
      ComplexMetric.Q,ComplexMetric.det,ComplexMetric.level,shiftH,shiftV,
      MetricData.H,MetricData.V,MetricData.Q,MetricData.det,MetricData.level,Prod.mk.eta,
      S.lift.first,S.lift.second,a,b,c,e,root]
    push_cast
    exact ⟨rfl,rfl,rfl⟩
  intro z p hp
  have dh := disc z p hp
  have v : HasDerivAt (S.relative.V z) (realQ S z p) p := by
    simpa using! ((S.g.derivatives (mc z) dh).2.comp p
      ((hasDerivAt_id' p).add_const (fderiv ℝ S.F z (1,0))))
  obtain ⟨a,d,k,l⟩ := S.relative.U.curv z p hp
  exact ⟨dh,S.relative.U.diff z p hp,v,by rw [v.unique d]; exact ⟨k,l⟩⟩

theorem RealControl.between {S : MetricSheet t m M β} (h : RealControl S)
    {z : ℝ × ℝ} {p p' : ℝ} (a : (z,p) ∈ S.relative.U.S) (b : (z,p') ∈ S.relative.U.S) :
    ∀ P ∈ [[p,p']], realQ S z P ∈ Icc m M :=
  fun P hp => (h.bend _ _ (S.relative.U.segment _ _ _ a b P hp)).2.2.2

end OuterAudit
end PlasmaLean.Circular.CoilControl.Newton
