/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSlice

/-! # Exact weighted time estimate with endpoint control -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open Real
variable {f : ℝ → ℝ → ℝ}

theorem Poly.flux_zero (a : Poly f) (k : ℕ) (t : ℝ) :
    slice (fluxRate k f) t = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=meridianFlux k f t) (f':=fluxRate k f t)
    (fun z _ => a.flux_deriv k t z)
    ((at_time (a.fluxRate_cont k) t).intervalIntegrable (-1) 1)
  exact h.trans ((sub_eq_zero.mpr
    ((flux_endpoints k f t).1.trans (flux_endpoints k f t).2.symm)))

theorem Poly.energy (a : Poly f) (k : ℕ) {t : ℝ} (p : 0 ≤ t) :
    slice (density k f) t + cost (square k (dt f)) t ≤
      slice (density k f) 0 + cost (square k (source k f)) t := by
  have b := a.densityRate_cont k
  have d := square_cont a.t.smooth.continuous k
  have e := square_cont (a.source_cont k) k
  have g := a.fluxRate_cont k
  have h := cost_mono (f:=fun s z => densityRate k f s z + square k (dt f) s z)
    (g:=fun s z => square k (source k f) s z + fluxRate k f s z)
    (b.add d) (e.add g) p (fun s _ hz => differential k f s hz)
  rw [cost_add b d,cost_add e g] at h
  have v : cost (fluxRate k f) t = 0 := by simp [cost,a.flux_zero]
  have u : cost (densityRate k f) t = slice (density k f) t - slice (density k f) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => der_slice (a.density_cont k) b (a.density_deriv k) s)
      ((continuous_slice b).intervalIntegrable _ _)
  linarith

theorem square_nonneg (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) {z : ℝ}
    (h : z ∈ Icc (-1:ℝ) 1) : 0 ≤ square k f t z :=
  mul_nonneg (mul_nonneg (exp_pos _).le (weight_pos k h)) (sq_nonneg _)

theorem square_cost_nonneg (k : ℕ) (g : ℝ → ℝ → ℝ) {t : ℝ} (p : 0 ≤ t) :
    0 ≤ cost (square k g) t :=
  intervalIntegral.integral_nonneg p fun _ _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ h => square_nonneg _ _ _ h

theorem square_density (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) {z : ℝ}
    (h : z ∈ Icc (-1:ℝ) 1) : square k f t z ≤ density k f t z := by
  unfold square density
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [mul_assoc (gap k)]
  exact (le_mul_of_one_le_left (mul_nonneg (weight_pos k h) (sq_nonneg _))
    (by linarith [gap_ge k] : 1 ≤ gap k)).trans
      (le_add_of_nonneg_left (mul_nonneg (weight_pos _ h) (sq_nonneg _)))

theorem density_nonneg (k : ℕ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ slice (density k f) t :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ h =>
    (square_nonneg _ _ _ h).trans (square_density k f t h)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
