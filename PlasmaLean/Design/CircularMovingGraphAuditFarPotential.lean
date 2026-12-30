/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditFarKernels

/-! # Exterior potential without a monopole -/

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
variable (i : CurvedFace) (a : HarmonicSide (core i.R i.z)ᶜ)

def bound (R : ℝ) (z : Plane) :=
  |a.u (i.toTestFace.map z)| * (|i.area z| * 4) + 2*R * |flux i a.Y z|

theorem bound_integrable (R : ℝ) : Integrable (bound i a R) cellMeasure :=
  cell_integrable ((((a.cu.continuous.comp i.ak.continuous).abs).mul
    ((jac_cont i.toClockFace).abs.mul continuous_const)).add
    (continuous_const.mul (flux_cont i a.cy.continuous).abs))

theorem kernel_bound {y : Space} {R : ℝ} (d : 2*R < ‖y‖) {q : Plane}
    (m : ‖i.toTestFace.map q‖ ≤ R) :
    ‖‖y‖^2 * (a.u (i.toTestFace.map q) * flux i (fun x => -inverseCube (x-y)) q -
      (1 / ‖i.toTestFace.map q-y‖ - 1/‖y‖) * flux i a.Y q)‖ ≤ bound i a R q := by
  let x := i.toTestFace.map q
  have c : |inner ℝ (-inverseCube (x-y)) (i.N q)| ≤ ‖-inverseCube (x-y)‖ := by
    simpa only [i.unit,mul_one] using abs_real_inner_le_norm (-inverseCube (x-y)) (i.N q)
  have r : ‖y‖^2 * |inner ℝ (-inverseCube (x-y)) (i.N q)| ≤ 4 :=
    (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans (gradient_cost m d)
  rw [Real.norm_eq_abs,mul_sub]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
    change ‖y‖^2 * (|a.u x| * |i.area q * inner ℝ (-inverseCube (x-y)) (i.N q)|) ≤ _
    rw [abs_mul]
    calc
      _ = |a.u x| * (|i.area q| * (‖y‖^2 * |inner ℝ (-inverseCube (x-y)) (i.N q)|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r
        (abs_nonneg _)) (abs_nonneg _)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (monopole m d) (abs_nonneg _)

theorem potential_bound {R : ℝ}
    (tr : ∀ q, ‖i.toTestFace.map q‖ ≤ R)
    (rep : SmoothBoundary.Represents i a Newtonian.mass)
    (zero : (∫ z, flux i a.Y z ∂cellMeasure) = 0)
    {y : Space} (d : 2*R < ‖y‖) (ext : y ∉ closure (core i.R i.z)) :
    ‖y‖^2 * ‖a.u y‖ ≤ (∫ z, bound i a R z ∂cellMeasure) / Newtonian.mass := by
  obtain ⟨c,f⟩ := far_cont i tr d
  have h := rep (show y ∈ (closure (core i.R i.z))ᶜ from ext)
  have g := flux_cont i a.cy.continuous
  have cf : Continuous ((a.u ∘ i.toTestFace.map) * flux i (fun x => -inverseCube (x-y))) := (a.cu.continuous.comp i.ak.continuous).mul f
  have cg := c.mul g
  dsimp only at h
  rw [cell_eq cf,cell_eq cg] at h
  have adj : (∫ z, (1 / ‖i.toTestFace.map z-y‖ - 1/‖y‖) * flux i a.Y z ∂cellMeasure) =
      ∫ z, 1 / ‖i.toTestFace.map z-y‖ * flux i a.Y z ∂cellMeasure := by
    simp only [sub_mul]
    have ig : Integrable (fun z => 1 / ‖i.toTestFace.map z-y‖ * flux i a.Y z) cellMeasure := cell_integrable cg
    rw [integral_sub ig ((cell_integrable g).const_mul _),
      integral_const_mul,zero,mul_zero,sub_zero]
  have ig1 : Integrable (fun z => a.u (i.toTestFace.map z) *
      flux i (fun x => -inverseCube (x-y)) z) cellMeasure := cell_integrable cf
  have ig2 : Integrable (fun z => (1 / ‖i.toTestFace.map z-y‖ - 1/‖y‖) *
      flux i a.Y z) cellMeasure := cell_integrable ((c.sub continuous_const).mul g)
  simp only [Pi.mul_apply,Function.comp_apply] at h
  rw [← adj,← integral_sub ig1 ig2] at h
  apply (le_div_iff₀ Newtonian.mass_pos).mpr
  have idn : ‖y‖^2 * ‖a.u y‖ * Newtonian.mass =
      ‖‖y‖^2 * (-Newtonian.mass * a.u y)‖ := by
    rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg Newtonian.mass_pos.le]
    ring
  rw [idn,← h,← integral_const_mul]
  exact norm_integral_le_of_norm_le (bound_integrable i a R)
    (ae_of_all _ fun z => kernel_bound i a d (tr z))
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
