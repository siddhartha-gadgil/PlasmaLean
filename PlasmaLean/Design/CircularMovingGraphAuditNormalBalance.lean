/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalJump

/-! # Pressure equality gives exact stress balance on both normal graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.QSRank
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable {Φ : Space ≃ₜ Space} {Ω : Set Space} {μ : ℝ}

theorem Base.balance (base : Base i o U V K F G H) (hp : 0 < μ) (p q : ℝ) :
    PeriodAudit.Balance i o μ p q := by
  intro Φ h Ω P Q Y A B inside vf vg vh f g k th ji jo
  have tf := fun r => h.tangent_vector i r (f r)
  have tgi := fun r => h.tangent_vector i r (g r)
  have tgo := fun r => h.tangent_vector o r (k r)
  have a := vf.contDiffOn
  have b := vg.contDiffOn
  have c := vh.contDiffOn
  constructor
  · refine moved_jump base.dom base.oo h vh.isOpen inside a b c
      vf.div_eq_zero vg.div_eq_zero vh.div_eq_zero ?_ ?_
    · intro r
      obtain ⟨s,hs⟩ := tf r
      obtain ⟨t,ht⟩ := tgi r
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
    · intro r
      obtain ⟨s,hs⟩ := tgo r
      obtain ⟨t,ht⟩ := th r
      exact ⟨s-t,by rw [map_sub,hs,ht]⟩
  intro v
  have eq : (fun x => row μ (PeriodAudit.pres A B p q x) v (PeriodAudit.field A B P Q Y x)) =
      PeriodAudit.field A B (row μ p v ∘ P) (row μ q v ∘ Q) (row μ 0 v ∘ Y) := by
    funext x
    unfold PeriodAudit.pres PeriodAudit.field piecewise
    split_ifs <;> rfl
  rw [eq]
  refine moved_jump base.dom base.oo h vh.isOpen inside
    ((row_smooth μ p v).comp_contDiffOn a) ((row_smooth μ q v).comp_contDiffOn b)
    ((row_smooth μ 0 v).comp_contDiffOn c)
    (fun _ hx => vf.row_div hx (mem_univ _) μ p v)
    (fun _ hx => vg.row_div hx (mem_univ _) μ q v)
    (fun _ hx => vh.row_div hx hx.1 μ 0 v)
    (fun r => row_jump hp ?_ (tf r) (tgi r) v)
    (fun r => row_jump hp ?_ (tgo r) (th r) v)
  · have j := ji r
    field_simp at j
    linarith
  · have j := jo r
    field_simp at j
    linarith

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
