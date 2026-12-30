/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarGradient

/-! # Cancellation of the exterior monopole for moved sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary
open InnerProductSpace Module
open scoped Laplacian
namespace FarAudit
/-- Tangency removes the monopole even for the moved, finite-regularity
boundary. No analytic parametrization of the moved sheet is used. -/
theorem zero_charge {R z : ℝ → ℝ → ℝ} (emb : Forms.EmbeddedTorus R z)
    (op : IsOpen (core R z)) (cp : IsCompact (closure (core R z)))
    {G : Set Space} {I : Space → Space} (vac : VacuumField G I)
    (sub : closure (core R z) ⊆ G) (face : range (Forms.torusMap R z) ⊆ G)
    (a : HarmonicSide (core R z)ᶜ)
    (tan : ∀ q, ∃ v, fderiv ℝ (Forms.torusMap R z) q v =
      I (Forms.torusMap R z q) + a.Y (Forms.torusMap R z q)) :
    ∫ x in core R z, fieldDiv a.Y x = 0 := by
  let K := closure (core R z) ∪ range (Forms.torusMap R z)
  have ck : IsCompact K := cp.union emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨r,pr,hr⟩ := ck.isBounded.subset_ball_lt 0 0
  let b : ContDiffBump (0 : Space) := ⟨r,r+1,pr,lt_add_one r⟩
  have cb : ContDiff ℝ 1 (⇑b) := b.contDiff
  have one (x) (h : x ∈ K) : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall (hr h))
  have ne (x) (h : x ∈ K) : (⇑b) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [isOpen_ball.mem_nhds (hr h)] with y hy using b.one_of_mem_closedBall (ball_subset_closedBall hy)
  obtain ⟨Y,cy,ky,eq⟩ := Stress.localize vac.isOpen ck.isClosed
    (vac.contDiffOn.of_le (by norm_num)) vac.div_eq_zero cb b.hasCompactSupport
    (inter_subset_right.trans (union_subset sub face))
  have c : ContDiff ℝ 1 (Y + ⇑b • a.Y) := cy.add (cb.smul a.cy)
  have k : HasCompactSupport (Y + ⇑b • a.Y) := ky.add b.hasCompactSupport.smul_right
  have e := Stress.core_div (W := Y + ⇑b • a.Y) emb op cp c k (by
    intro q
    obtain ⟨v,d⟩ := tan q
    have h : Forms.torusMap R z q ∈ K := Or.inr (mem_range_self _)
    exact ⟨v,by rw [d,Pi.add_apply,(eq _ h).1,Pi.smul_apply',one _ h,one_smul,one_smul]⟩)
  rw [← e]
  apply setIntegral_congr_fun op.measurableSet
  intro x hx
  have h : x ∈ K := Or.inl (subset_closure hx)
  have dy : fieldDiv Y x = 0 := by rw [(eq _ h).2,(ne x h).fderiv_eq,fderiv_const_apply]; rfl
  have ex : (Y + ⇑b • a.Y) =ᶠ[𝓝 x] Y + a.Y := by
    filter_upwards [ne x h] with y hy
    simp only [Pi.add_apply,Pi.smul_apply',hy,one_smul]
  rw [fieldDiv,fieldDiv,ex.fderiv_eq,fderiv_add (cy.differentiable one_ne_zero x)
    (a.cy.differentiable one_ne_zero x)]
  simp only [fieldDiv,divOp,add_apply,PiLp.add_apply,Finset.sum_add_distrib] at dy ⊢
  rw [dy,zero_add]

theorem charge_cut {U V : Set Space} (op : IsOpen U) (ov : IsOpen V)
    (sub : U ⊆ V) (a : HarmonicSide Uᶜ) :
    (∫ x in V, fieldDiv a.Y x) = ∫ x in U, fieldDiv a.Y x := by
  rw [← integral_indicator op.measurableSet,← integral_indicator ov.measurableSet]
  congr 1
  funext x
  by_cases u : x ∈ U
  · rw [indicator_of_mem u,indicator_of_mem (sub u)]
  rw [indicator_of_notMem u]
  by_cases v : x ∈ V
  · rw [indicator_of_mem v,a.harm x u]
  rw [indicator_of_notMem v]
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
