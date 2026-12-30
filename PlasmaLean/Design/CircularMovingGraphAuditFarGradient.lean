/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarPotential

/-! # The interior derivative estimate at infinity -/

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
theorem harmonic {D : Set Space} (a : HarmonicSide D) {U : Set Space}
    (op : IsOpen U) (sub : U ⊆ D) : HarmonicOnNhd a.u U := by
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have e : EqOn (fderiv ℝ a.u) (L ∘ a.Y) U := fun x hx =>
    ContinuousLinearMap.ext (a.grad x (sub hx))
  have cu : ContDiffOn ℝ 2 a.u U := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen op]
    exact ⟨(a.cu.differentiable one_ne_zero).differentiableOn,by simp,
      (L.contDiff.comp a.cy).contDiffOn.congr e⟩
  have lap (x) (hx : x ∈ U) : Δ a.u x = 0 := by
    have ev : fderiv ℝ a.u =ᶠ[𝓝 x] L ∘ a.Y := Filter.mem_of_superset (op.mem_nhds hx) e
    rw [laplacian_eq_sum_fderiv_fderiv,ev.fderiv_eq,
      fderiv_comp x L.differentiableAt (a.cy.differentiable one_ne_zero x),L.fderiv]
    have h := a.harm x (sub hx)
    unfold fieldDiv divOp at h
    change ∑ j, inner ℝ (fderiv ℝ a.Y x (coordVec j)) (coordVec j) = 0
    simpa [coordVec,EuclideanSpace.inner_single_right] using h
  have har : HarmonicOnNhd a.u U := fun x hx =>
    ⟨cu.contDiffAt (op.mem_nhds hx),Filter.mem_of_superset (op.mem_nhds hx) lap⟩
  exact har

/-- Explicit forms of the potential and field orders at infinity. -/
def Decay (u : Space → ℝ) (Y : Space → Space) : Prop :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x, R ≤ ‖x‖ →
    ‖x‖^2 * ‖u x‖ ≤ C ∧ ‖x‖^3 * ‖Y x‖ ≤ C

theorem upgrade {D : Set Space} (a : HarmonicSide D) {R C : ℝ}
    (p : 0 < R) (r : 0 < C)
    (h : ∀ x, R < ‖x‖ → x ∈ D ∧ ‖x‖^2 * ‖a.u x‖ ≤ C) :
    Decay a.u a.Y := by
  let K := 2 ^ finrank ℝ Space * (finrank ℝ Space : ℝ)
  have pk : 0 ≤ K := by unfold K; positivity
  refine ⟨2*R,(1+16*K)*C,by positivity,by positivity,?_⟩
  intro x hx
  have px : 0 < ‖x‖ := by linarith
  have c (y) (hy : y ∈ ball x (2*(‖x‖/4))) : R < ‖y‖ ∧ ‖x‖ ≤ 2*‖y‖ := by
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
    constructor <;> linarith [norm_sub_norm_le x y]
  have su : ball x (2*(‖x‖/4)) ⊆ D := fun y m => (h y (c y m).1).1
  have bd (y) (hy : y ∈ ball x (2*(‖x‖/4))) : ‖a.u y‖ ≤ 4*C/‖x‖^2 := by
    obtain ⟨py,ey⟩ := c y hy
    rw [le_div_iff₀ (by positivity)]
    have hl : ‖x‖^2 ≤ 4*‖y‖^2 := by nlinarith [norm_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_left hl (norm_nonneg (a.u y)),(h y py).2]
  have q := harmonic a isOpen_ball su
  have l := q.norm_fderiv_le_of_norm_le bd (by positivity)
  have e : fderiv ℝ a.u x = innerSL ℝ (a.Y x) := ContinuousLinearMap.ext
    (a.grad x (h x (by linarith)).1)
  rw [e] at l
  have eq : ‖innerSL ℝ (a.Y x)‖ = ‖a.Y x‖ := (InnerProductSpace.toDual ℝ Space).norm_map _
  rw [eq] at l
  have hc := (h x (by linarith)).2
  constructor
  · nlinarith
  · calc
      _ ≤ ‖x‖^3 * ((K/(‖x‖/4)) * (4*C/‖x‖^2)) :=
        mul_le_mul_of_nonneg_left l (by positivity)
      _ = 16*K*C := by field_simp; ring
      _ ≤ _ := by linarith
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
