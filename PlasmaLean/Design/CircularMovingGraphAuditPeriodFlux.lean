/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodCell
public import PlasmaLean.Design.CircularMovingGraphAuditNormalIntegral

/-! # Decay from cancellation of the exterior flux on a moved normal boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

open AmbientShift
theorem moved_zero_charge (o : CurvedFace) (oo : IsOpen (core o.R o.z))
    (out : o.Outward (core o.R o.z)) (cp : IsCompact (closure (core o.R o.z)))
    {Φ : Space ≃ₜ Space} (rΦ : RegularMove Φ)
    {G : Set Space} {I : Space → Space} (vac : VacuumField G I)
    (sub : closure (Φ '' core o.R o.z) ⊆ G)
    (a : HarmonicSide (Φ '' core o.R o.z)ᶜ)
    (tan : ∀ q, ∃ v, fderiv ℝ (movedPoint Φ o) q v =
      (I + a.Y) (movedPoint Φ o q)) :
    ∫ x in Φ '' core o.R o.z, fieldDiv a.Y x = 0 := by
  have op := Φ.isOpenMap _ oo
  let K := closure (Φ '' core o.R o.z)
  have ck : IsCompact K := by
    unfold K
    rw [← Φ.image_closure]
    exact cp.image Φ.continuous
  obtain ⟨r,pr,hr⟩ := ck.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Space) := ⟨r,r+1,pr,lt_add_one r⟩
  have cb : ContDiff ℝ 1 (⇑b) := b.contDiff
  have one (x) (h : x ∈ K) : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall (hr h))
  have ne (x) (h : x ∈ K) : (⇑b) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [isOpen_ball.mem_nhds (hr h)] with y hy using b.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨Y,cy,ky,eq⟩ := Stress.localize vac.isOpen ck.isClosed
    (vac.contDiffOn.of_le (by norm_num)) vac.div_eq_zero cb b.hasCompactSupport
    (inter_subset_right.trans sub)
  have c : ContDiff ℝ 1 (Y + ⇑b • a.Y) := cy.add (cb.smul a.cy)
  have k : HasCompactSupport (Y + ⇑b • a.Y) := ky.add b.hasCompactSupport.smul_right
  have e := TraceAudit.moved_div o oo cp rΦ (Y := Y + ⇑b • a.Y) c k (by
    intro q
    obtain ⟨v,d⟩ := tan q
    have h : movedPoint Φ o q ∈ K := edge_inside o out Φ (mem_range_self q)
    exact ⟨v,by rw [d,Pi.add_apply,Pi.add_apply,(eq _ h).1,Pi.smul_apply',one _ h,one_smul,one_smul]⟩)
  rw [← e]
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  have h : x ∈ K := subset_closure hx
  have dy : fieldDiv Y x = 0 := by rw [(eq _ h).2,(ne x h).fderiv_eq,fderiv_const_apply]; rfl
  have ex : (Y + ⇑b • a.Y) =ᶠ[𝓝 x] Y + a.Y := by
    filter_upwards [ne x h] with y hy
    simp only [Pi.add_apply,Pi.smul_apply',hy,one_smul]
  rw [fieldDiv,fieldDiv,ex.fderiv_eq,fderiv_add (cy.differentiable one_ne_zero x)
    (a.cy.differentiable one_ne_zero x)]
  simp only [fieldDiv,divOp,add_apply,PiLp.add_apply,Finset.sum_add_distrib] at dy ⊢
  rw [dy,zero_add]


end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
