/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapFactor

/-! # Extracting the logarithmic cooling factor from the cap volume -/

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

/-- A concave lower bound on minus the logarithm of the fraction,
shifted by the mild cooling constant. -/
def price (h : ℝ) := 30 + h + 3.5 * Real.log h +
  0.5 * Real.log (h-1) - Real.log 4

theorem Geometry.log_price (g : Geometry O f z₀ p n r t L) (m : MeasurableSet O)
    (q : 0 < fraction r O z₀) (l : 1.5 ≤ Cap.depth t) :
    price (Cap.depth t) ≤ 30 - Real.log (fraction r O z₀) := by
  have h := depth_pos g.depth
  have i : 0 < t := by
    rcases g.depth.1.eq_or_lt with a|a
    · norm_num [Cap.depth,← a] at l
    exact a
  have s : fraction r O z₀ * t * (Cap.depth t)^4 ≤ 4 * Real.exp (-Cap.depth t) := by
    rw [mul_right_comm]
    have j := (le_div_iff₀ (pow_pos h 4)).mp (g.volume_bound m i)
    refine (mul_le_mul_of_nonneg_right j i.le).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right factor_bound i.le,i]
  have k := Real.log_le_log (by positivity) s
  rw [Real.log_mul (mul_pos q i).ne' (pow_pos h 4).ne',Real.log_mul q.ne' i.ne',
    Real.log_pow,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at k
  have w : Cap.depth t * t^2 = Cap.depth t - 1 := by
    have u : Cap.depth t * (1-t^2) = 1 := inv_mul_cancel₀ (inv_pos.mp h).ne'
    linarith only [u]
  have j := congrArg Real.log w
  rw [Real.log_mul h.ne' (pow_pos i 2).ne',Real.log_pow] at j
  push_cast at k j
  unfold price
  linarith only [k,j]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
