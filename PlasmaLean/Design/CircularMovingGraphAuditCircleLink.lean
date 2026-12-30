/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleGauss

/-! # The reversed unit filament has positive longitude period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

def reverse := ringPath (coordVec 0) (coordVec 0) (-coordVec 2) 1

theorem reverse_eq (t : ℝ) : reverse t = link (2*π-t) := by
  simp [reverse,link,ringPath,cos_two_pi_sub,sin_two_pi_sub]

theorem reverse_ok {K : Set Space} (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1) :
    LoopOK K reverse ∧ Round reverse := by
  have h₀ : ‖coordVec 0‖ = 1 := by simp [coordVec]
  have h₂ : ‖-coordVec 2‖ = 1 := by simp [coordVec]
  have h : ⟪coordVec 0,-coordVec 2⟫ = 0 := by simp [coordVec]
  have ind := basis h₀ h₂ h
  refine ⟨⟨ring_smooth _ _ _ _,ring_periodic _ _ _ _,
    fun _ _ e => ring_injective one_pos ind e,?_,ring_regular one_pos ind⟩,
    ⟨_,_,_,_,one_pos,h₀,h₂,h,rfl⟩⟩
  intro t
  rw [reverse_eq]
  exact (link_ok small).2.2.2.1 _

theorem reverse_field (μ : ℝ) :
    filamentField μ 1 reverse 0 (2*π) = linkField μ (-1) := by
  funext x
  have d (t : ℝ) : deriv reverse t = -deriv link (2*π-t) := by
    simp [reverse,link,ring_deriv,cos_two_pi_sub,sin_two_pi_sub,add_comm]
  have e : (fun t => filamentKernel reverse t x) =
      fun t => -filamentKernel link (2*π-t) x := by
    funext t
    simp only [filamentKernel,reverse_eq,d,← crossBilinear_apply,map_neg,neg_apply,smul_neg]
  have c := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π)
    (fun t => filamentKernel link t x) (2*π)
  rw [sub_self,sub_zero] at c
  rw [filamentField,linkField,filamentField,e,intervalIntegral.integral_neg,c]
  simp [neg_div]

theorem periods {R z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus R z) (thin : Thin R z)
    (μ θ φ : ℝ) :
    let H := filamentField μ 1 reverse 0 (2*π)
    poloidalPeriod H R z φ = 0 ∧ toroidalPeriod H R z θ = μ := by
  intro H
  unfold H
  rw [reverse_field]
  simpa only [signed_link,mul_neg_one,neg_neg] using link_periods tor thin μ (-1) θ φ

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
