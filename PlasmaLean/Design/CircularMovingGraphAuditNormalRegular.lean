/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalSolution

/-! # Regularity of all physical traces and C¹ convergence inside the plasma -/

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
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

variable {h : X K} {O : Set Space}

theorem Data.traces (d : Data i o h) (r : ReferenceStack i o l μ p q U V O)
    (pl : 0 < l) (base : Base i o U V K i.X i.Y H)
    (lift : Deformation i o K L D) (away : circle 0 ∉ L)
    (model : ∀ᶠ w in 𝓝 (0,h), d.models l D L i.X i.Y H w)
    {M : Set Space} (cp : IsCompact M) (ss : M ⊆ core i.R i.z \ L)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ w in 𝓝 (0,h), (ContDiffAt ℝ 1 (l • d.A) w ∧ ContDiffAt ℝ 1 (l • d.B) w ∧
      ContDiffAt ℝ 1 (l • d.C) w ∧ ContDiffAt ℝ 1 (l • d.E) w ∧
      ContDiffAt ℝ 1 (d.pressure l μ p q) w) ∧
    ∃ Φ P Q, d.Solution D l w Φ P Q ∧ M ⊆ Φ '' core i.R i.z ∧
      ∀ y ∈ M, ‖P y - (l • i.X) y‖ < ε ∧
        ‖fderiv ℝ P y - fderiv ℝ (l • i.X) y‖ < ε := by
  have to0 : Tendsto (fun w : Parameter K => -w.1.1) (𝓝 (0,h)) (𝓝 0) := by
    simpa only [Prod.fst_zero,neg_zero] using
      (show Continuous (fun w : Parameter K => -w.1.1) by fun_prop).continuousAt
        (x := (0,h)) |>.tendsto
  have lim := base.core_limit lift cp ss (div_pos pe pl)
  filter_upwards [d.neighbourhood l μ p q,model,to0.eventually (lift.plasma r),to0.eventually lim]
    with w cw m nu bound
  obtain ⟨Φ,e,reg,a,b,c,ha,_,_,_,S,P,Q,_,_,inc,sk,hp,hq,ti,ts,to',ea,eb,ec,ext⟩ := m
  obtain ⟨np,nq⟩ := nu Φ e reg a b S P Q inc hp hq w.1.2
  have cover := inc.trans (interior_subset.trans sk)
  have op : IsOpen (Φ '' core i.R i.z) := Φ.isOpenMap _ r.dom.oi
  have vp := hp.vacuum.mono op (subset_inter (interior_maximal (Subset.refl _) op)
    ((image_mono r.dom.nested).trans (subset_closure.trans inc)))
  have vq := hq.vacuum.mono isOpen_interior (subset_inter (Subset.refl _)
    (interior_subset.trans ((image_mono sdiff_subset).trans (subset_closure.trans inc))))
  refine ⟨cw,Φ,l • P,(1+w.1.2) • l • Q,?_,?_,?_⟩
  · have cc : ContDiff ℝ 1 Q := hq.regular.of_le (by norm_num)
    refine ⟨e,reg,cover,contDiff_const.smul (hp.regular.of_le (by norm_num)),
      contDiff_const.smul (contDiff_const.smul cc),vp.smul l,(vq.smul l).smul _,
      np,nq,?_,?_,?_,?_,?_,?_,?_⟩
    · intro y
      rw [ea,Pi.smul_apply]
    · intro y
      rw [eb,Pi.smul_apply,Pi.smul_apply,smul_comm]
    · intro y
      rw [ec,Pi.smul_apply,Pi.smul_apply,smul_comm]
    · intro y
      rw [Pi.smul_apply,real_inner_smul_left,ti,mul_zero]
    · intro y
      simp only [Pi.smul_apply,real_inner_smul_left,ts,mul_zero]
    · intro y
      simp only [Pi.smul_apply,real_inner_smul_left,to',mul_zero]
    have car := carry o Φ (lift.unchanged e away).1
    unfold ExteriorTrace at ext
    rw [← car] at ext
    obtain ⟨u,mu,ev,t⟩ := ext
    have surf : range (movedPoint Φ o) ⊆ interior K := by
      rintro _ ⟨z,rfl⟩
      apply cover
      rw [← Φ.image_closure,o.closure_core_eq r.oo]
      exact mem_image_of_mem Φ (.inr (mem_range_self _))
    have same (z) : (value w.2 + u.Y) (movedPoint Φ o z) = l • tr.field z (d.E w) := by
      let y : ↥K := ⟨movedPoint Φ o z,interior_subset (surf (mem_range_self z))⟩
      have er := ev z y.property
      rw [code_eval,← value_at] at er
      exact er
    refine ⟨u,mu,((value_vacuum w.2).contDiffOn.of_le (by norm_num)).add u.cy.contDiffOn,
      same,?_⟩
    intro z
    rw [same]
    exact t z
  · exact fun y hy => ⟨y,(ss hy).1,(lift.unchanged e (ss hy).2).1⟩
  intro y hy
  obtain ⟨a₁,a₂⟩ := bound Φ e a ha S P inc hp y hy
  have dx := (r.vi.analyticOnNhd y (r.dom.first (subset_closure (ss hy).1))).differentiableAt
  have dp := hp.regular.differentiable (by norm_num) y
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg pl.le,
    fderiv_const_smul dp,fderiv_const_smul dx]
  have eq : l • fderiv ℝ P y - l • fderiv ℝ i.X y = l • (fderiv ℝ P y - fderiv ℝ i.X y) :=
    (smul_sub l (fderiv ℝ P y) (fderiv ℝ i.X y)).symm
  rw [eq,norm_smul,Real.norm_of_nonneg pl.le]
  exact ⟨(lt_div_iff₀' pl).mp a₁,(lt_div_iff₀' pl).mp a₂⟩

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
