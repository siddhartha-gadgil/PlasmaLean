/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeEffective

/-! # Pressure regime away from the dilute rim -/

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

namespace EdgePrice

theorem far (l : 3 ≤ h) : 36 ≤ floor h := by
  have i : 0 < h := by linarith
  have j : 0 < h-1 := by linarith
  have f : 4/h ≤ 4/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) l
  have g : 0.5/(h-1) ≤ 0.5/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have k := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by linarith : 5 ≤ h+2)
  have v : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold floor
  linarith only [f,g,k,v,l,Real.log_two_lt_d9,Real.log_five_gt_d9]

theorem moderate {θ : ℝ} (w : θ ∈ Icc (0.01:ℝ) 1) :
    30-Real.log θ < 36 := by
  have l := Real.log_le_log (by norm_num : (0:ℝ) < 0.01) w.1
  have a : 1 < Real.exp 6 * 0.01 := by
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 6) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    linarith
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_one,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at a
  linarith only [l,a]

theorem middle_cost {Y : ℝ} (p : 0 < Y) (l : 1.6 ≤ h) (e : floor h ≤ Y) (j : Y < 36) :
    ((Y/30)⁻¹)^6 * envelope h ≤ 15 := by
  have k : h ≤ 3 := le_of_not_gt (fun q => j.not_ge ((far q.le).trans e))
  have u : (1.438*h+1.841)*27000 ≤ 3.8*Y^3 := by
    linarith only [l,k,e,EdgePrice.segment (by norm_num) l k EdgePrice.knots.1
      EdgePrice.knots.2.1,tangent 34.23 (by norm_num) p.le]
  have v := pow_le_pow_left₀ (by linarith only [l]) u 2
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  linarith only [envelope_bound h,v,pow_nonneg p.le 6]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
