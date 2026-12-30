/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoreJets
public import PlasmaLean.Design.CircularMovingNewtonRepresentation
public import PlasmaLean.Design.CircularMovingTraceBalance
public import PlasmaLean.Design.CircularStackPoleVacuum

/-! # Uniform cancellation of the monopole term in the exterior potential -/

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
variable {x y : Space} {R : ℝ}

theorem sep (m : ‖x‖ ≤ R) (d : 2*R < ‖y‖) :
    0 < ‖y‖ ∧ 0 < ‖x-y‖ ∧ ‖y‖ ≤ 2*‖x-y‖ := by
  have h : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
  exact ⟨by linarith [norm_nonneg x],by linarith [norm_nonneg x],by linarith⟩

theorem monopole (m : ‖x‖ ≤ R) (d : 2*R < ‖y‖) :
    ‖y‖^2 * |1/‖x-y‖ - 1/‖y‖| ≤ 2*R := by
  obtain ⟨py,pz,le⟩ := sep m d
  have a : |‖y‖ - ‖x-y‖| ≤ R := by
    rw [norm_sub_rev x y]
    exact (abs_norm_sub_norm_le y (y-x)).trans (by simpa)
  rw [div_sub_div _ _ pz.ne' py.ne',one_mul,mul_one,abs_div,abs_of_pos (mul_pos pz py)]
  calc
    _ = ‖y‖ / ‖x-y‖ * |‖y‖ - ‖x-y‖| := by field_simp
    _ ≤ _ := mul_le_mul ((div_le_iff₀ pz).mpr le) a (abs_nonneg _) zero_le_two

theorem gradient_cost (m : ‖x‖ ≤ R) (d : 2*R < ‖y‖) :
    ‖y‖^2 * ‖-inverseCube (x-y)‖ ≤ 4 := by
  obtain ⟨py,pz,le⟩ := sep m d
  rw [norm_neg,inverseCube,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith [sq_nonneg (‖y‖ - 2*‖x-y‖)]

theorem far_cont (i : CurvedFace) (m : ∀ q, ‖i.toTestFace.map q‖ ≤ R) (d : 2*R < ‖y‖) :
    Continuous ((fun x => 1 / ‖x-y‖) ∘ i.toTestFace.map) ∧
    Continuous (flux i (fun x => -inverseCube (x-y))) := by
  have cm := i.ak.continuous.sub (continuous_const (y := y))
  have pos (q) := (sep (m q) d).2.1
  refine ⟨continuous_const.div cm.norm (fun q => (pos q).ne'),?_⟩
  exact (jac_cont i.toClockFace).mul
    ((((cm.norm.pow 3).inv₀ (fun q => (pow_pos (pos q) _).ne')).smul cm).neg.inner i.cn)
end FarAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
