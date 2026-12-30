/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditSweepInvariant

/-! # The section primitive on returning annular curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology Interval
open Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Persist
namespace Persist
open GraphMetric

namespace BandAction

variable {a : ℝ} {B : Space → Space}

abbrev Runs (B : Space → Space) (a : ℝ) (z : Plane) :=
  Travels {x | infDist x mirrorAxis < a} B (2*π) z

theorem Window.potential (d : Window B a) (κ : ℝ) :
    ∃ f : Plane → ℝ,
      (∀ q ∈ ball (0:Plane) a, Runs B a q → ContDiffAt ℝ 1 f q ∧
        fderiv ℝ f q (0,1) = κ * fluxWeight B q) ∧
      ∀ Y : ℝ → Plane, ContDiff ℝ 2 Y → Function.Periodic Y (2*π) →
        (∀ t, Y t ∈ ball (0:Plane) a) → (∀ t, Runs B a (Y t)) →
          action f (back B (2*π) ∘ Y) = action f Y := by
  refine ⟨fun q => κ * A B (0,q),?_,?_⟩
  · intro q mq h
    obtain ⟨X,e,_,g⟩ := h
    have u : infDist (Persist.point (0,q)) mirrorAxis < a := by
      rw [← e]
      exact (g 0 ⟨neg_nonpos.mpr two_pi_pos.le,two_pi_pos.le⟩).2.1
    have pos : 0 < 1 + q.1 := by
      simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at mq
      linarith [mq.1,neg_le_abs q.1,d.small]
    obtain ⟨ca,_,da,_⟩ := d.gauge (d.radial pos u)
    refine ⟨contDiffAt_const.mul ((ca.comp q (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by norm_num)),?_⟩
    let L : Plane →L[ℝ] Cyl := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)
    have dl : HasFDerivAt (fun y : Plane => ((0:ℝ),y)) L q := L.hasFDerivAt
    have ef := ((ca.differentiableAt (by norm_num)).hasFDerivAt.comp q dl).const_mul κ
    change fderiv ℝ (fun y : Plane => κ * (A B ∘ Prod.mk (0:ℝ)) y) q (0,1) = _
    rw [ef.fderiv]
    change κ * partialAt (A B) (0,0,1) (0,q) = _
    rw [da]
    rfl
  · intro Y cy py my tr
    have mul (Z : ℝ → Plane) : action (fun q => κ * A B (0,q)) Z =
        κ * action (fun q => A B (0,q)) Z := by
      simp only [action,mul_assoc,intervalIntegral.integral_const_mul]
    rw [mul,mul,d.invariant cy py my tr]

end BandAction

end Persist
end PlasmaLean.Circular.Construction.Flow
