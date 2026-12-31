/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapExponent

/-! # Concave chords and cubic tangents for the mild transition -/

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
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

theorem weighted_log {a b h : ℝ} (p : 0 < a) (l : a ≤ h) (m : h ≤ b) :
    (b-h) * Real.log a + (h-a) * Real.log b ≤ (b-a)*Real.log h := by
  have q := p.trans_le l
  have r := q.trans_le m
  have t {y : ℝ} (e : 0 < y) : h * (Real.log y - Real.log h) ≤ y-h := by
    rw [← Real.log_div e.ne' q.ne']
    have z := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos e q)) q.le
    rwa [mul_sub,mul_div_cancel₀ _ q.ne',mul_one] at z
  apply (mul_le_mul_iff_right₀ q).mp
  linarith only [mul_le_mul_of_nonneg_left (t p) (sub_nonneg.mpr m),
    mul_le_mul_of_nonneg_left (t r) (sub_nonneg.mpr l)]

theorem chord {a b h : ℝ} (p : 1 < a) (l : a ≤ h) (m : h ≤ b) :
    (b-h)*price a+(h-a)*price b ≤ (b-a)*price h := by
  unfold price
  linarith only [weighted_log (zero_lt_one.trans p) l m,
    weighted_log (sub_pos.mpr p) (by linarith : a - 1 ≤ h - 1) (by linarith : h - 1 ≤ b - 1)]

theorem segment {a b h x y : ℝ} (p : 1 < a) (l : a ≤ h) (m : h ≤ b)
    (s : x ≤ price a) (t : y ≤ price b) :
    (b-h)*x+(h-a)*y ≤ (b-a)*price h :=
  (add_le_add (mul_le_mul_of_nonneg_left s (sub_nonneg.mpr m))
    (mul_le_mul_of_nonneg_left t (sub_nonneg.mpr l))).trans (chord p l m)

theorem tangent {x : ℝ} (T : ℝ) (m : 0 ≤ T) (e : 0 ≤ x) :
    3*T^2*x - 2*T^3 ≤ x^3 := by
  linarith only [mul_nonneg (sq_nonneg (x-T)) (show 0 ≤ x+2*T from by positivity)]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
