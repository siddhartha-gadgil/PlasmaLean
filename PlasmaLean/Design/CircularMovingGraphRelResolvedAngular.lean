/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuum

/-! # Convergence of the dipole and traceless terms in the smooth kinetic layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {l P γ : ℕ → ℝ} {S : ℕ → Space →ₗ[ℝ] Space} {J : ℕ → Space}
    {b p q : ℝ}

theorem trace_limit (small : ∀ n, ∀ x : Space, |⟪S n x,x⟫| ≤ γ n * ‖x‖^2)
    (z : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n => thirdTrace (S n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (Real.norm_eq_abs _).trans_le (trace_bound (small n))) z

theorem quadratic_limit (small : ∀ n, ∀ x : Space, |⟪S n x,x⟫| ≤ γ n * ‖x‖^2)
    (z : Tendsto γ atTop (𝓝 0)) {x : ℕ → Space} {v : Space}
    (a : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => ⟪S n (x n),x n⟫) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := z.mul (a.norm.pow 2)
  rw [zero_mul] at h
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (Real.norm_eq_abs _).trans_le (small n _)) h

theorem angular_limit (m : Mixture) (pb : 0 < b)
    (hl : Tendsto l atTop (𝓝 b)) (hp : Tendsto P atTop (𝓝 p))
    (small : ∀ n, ∀ x : Space, |⟪S n x,x⟫| ≤ γ n * ‖x‖^2)
    (z : Tendsto γ atTop (𝓝 0)) {d x : ℕ → Space} {v : Space}
    (hd : Tendsto d atTop (𝓝 0)) (a : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun n => shape (m.number (l n) (P n) (S n)) (d n)
      ((m.moments (l n)).adjust weights (l n)) (axes (S n)) (x n)) atTop
      (𝓝 (m.number b p 0)) := by
  have tr := trace_limit small z
  have qt := quadratic_limit small z a
  have j := (hp.add tr).div ((hl.pow 2).mul ((m.smooth_total.continuous.tendsto b).comp hl))
    (mul_pos (pow_pos pb _) (m.moments b).total_pos).ne'
  have k := (qt.sub (tr.mul (a.norm.pow 2))).div
    ((hl.pow 2).mul ((m.smooth_quad.continuous.tendsto b).comp hl))
    (mul_pos (pow_pos pb _) (m.moments b).quad).ne'
  simp only [shape,Moments.adjusted,deviator]
  simpa [Mixture.number,Moments.count,thirdTrace,Function.comp_def] using
    (j.add (hd.inner (𝕜:=ℝ) a)).add k

theorem dipole_limit (m : Mixture) (pb : 0 < b) (pq : 0 < q)
    (hl : Tendsto l atTop (𝓝 b)) (hj : Tendsto J atTop (𝓝 0)) :
    Tendsto (fun n => (m.moments (l n)).deuteron q (l n) (J n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (m.moments (l n)).electron q (l n) (J n)) atTop (𝓝 0) := by
  have z := (hl.const_mul q).mul ((m.smooth_det.continuous.tendsto b).comp hl)
  have u : q * b * (m.moments b).determinant ≠ 0 :=
    (mul_pos (mul_pos pq pb) (m.moments b).invertible).ne'
  have h (x : ℝ) := ((tendsto_const_nhds (x:=x)).div z u).smul hj
  simp only [smul_zero] at h
  exact ⟨h (2*(m.moments 0).AE),h (-(m.moments 0).AD)⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
