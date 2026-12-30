/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalBase

/-! # The three weak Neumann responses for normal graphs -/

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

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

theorem Base.responses (base : Base i o U V K F G H) (lift : Deformation i o K L D) :
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis 19 t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis 19 t.2) Y - shapeWork i i.Y (synthesis 19 t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis 19 t.2) Y) := by
  have axis := base.axis
  obtain ⟨dom,oi,oo,nest,inside,cf,cg,ch,vf,vg,vh,fi,gi,go,ho⟩ := base
  obtain ⟨cp,sub,c,fix,shift,tr₁,tr₂⟩ := lift
  have sm := c.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 15)
  have vi (t q) : ⟪D t (i.toTestFace.map q),i.N q⟫ = synthesis 19 t.1 q := by
    rw [tr₁,real_inner_smul_left,real_inner_self_eq_norm_sq,i.unit]; ring
  have vo (t q) : ⟪D t (o.toTestFace.map q),o.N q⟫ = synthesis 19 t.2 q := by
    rw [tr₂,real_inner_smul_left,real_inner_self_eq_norm_sq,o.unit]; ring
  let M := L ∪ (range i.toTestFace.map ∪ range o.toTestFace.map)
  have cm : IsCompact M := cp.union (i.emb.periodicTorus.isCompact_range_torusMap.union
    o.emb.periodicTorus.isCompact_range_torusMap)
  have sub' : M ⊆ interior K := by
    apply union_subset sub
    apply union_subset
    · apply Subset.trans _ (nest.trans (subset_closure.trans inside))
      rw [i.closure_core_eq oi]
      exact subset_union_right
    apply Subset.trans _ inside
    rw [o.closure_core_eq oo]
    exact subset_union_right
  have fm (t y) (h : y ∉ M) : D t y = 0 := fix t y (fun m => h (Or.inl m))
  obtain ⟨a,b,d⟩ := stack_response_local D i o cm sm fm oi oo axis dom.ci dom.co nest
    (fun _ m => Or.inr (Or.inl m)) (fun _ m => Or.inr (Or.inr m))
    (cf.regular.localRegular.mono sub') (cg.regular.localRegular.mono sub') (ch.regular.localRegular.mono sub')
    (fun x h => vf x ⟨h.1,sub' h.2⟩) (fun x h => vg x ⟨h.1,sub' h.2⟩)
    (fun x h => vh x ⟨h.1,sub' h.2⟩) fi gi go ho vi vo
  exact ⟨a,b,d⟩

theorem Base.current (base : Base i o U V K F G H) (lift : Deformation i o K L D) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ a b c,
        WeakCorrection D (core i.R i.z) F x a →
        WeakCorrection D (core o.R o.z \ core i.R i.z) G x b →
        WeakCorrection D (core o.R o.z)ᶜ H x c → CurrentTraces i o 9 a b c := by
  have axis := base.axis
  obtain ⟨dom,oi,oo,nest,inside,cf,cg,ch,vf,vg,vh,fi,gi,go,ho⟩ := base
  obtain ⟨cp,sub,c,fix,shift,tr₁,tr₂⟩ := lift
  have sm := c.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 15)
  have sp (x : SurfacePair) : ContDiff ℝ 15 (D x) := c.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Ωi,opi,si,ci⟩ := cf.regular
  obtain ⟨Ωg,opg,sg,cg'⟩ := cg.regular
  obtain ⟨Ωo,opo,so,co⟩ := ch.regular
  have sg' : closure (core o.R o.z \ core i.R i.z) ∩ L ⊆ Ωg := by
    have inc : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
      closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff dom.oi)
    exact fun _ h => sg ⟨inc h.1,sub h.2⟩
  have si' : closure (core i.R i.z) ∩ L ⊆ Ωi := fun _ h => si ⟨h.1,sub h.2⟩
  have so' : closure (core o.R o.z)ᶜ ∩ L ⊆ Ωo := by
    rw [dom.oo.isClosed_compl.closure_eq]
    exact fun _ h => so ⟨h.1,sub h.2⟩
  filter_upwards [correction_regular (n := 14) D cp sm fix dom.oi.measurableSet opi si' ci,
    correction_regular (n := 14) D cp sm fix (dom.oo.measurableSet.diff dom.oi.measurableSet) opg sg' cg',
    correction_regular (n := 14) D cp sm fix dom.oo.measurableSet.compl opo so' co] with x ri rg ro
  intro u v w hu hv hw
  exact angular_currents_two u v w (ri (sp x) u hu) (rg (sp x) v hv) (ro (sp x) w hw)
    (s := 13) (by norm_num) (by norm_num) oi oo axis dom.ci dom.co nest




end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
