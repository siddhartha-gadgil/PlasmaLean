/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeVolume

/-! # A concave lower bound for the actual cooling exponent -/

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

def floor (h : ℝ) := 30+h - 4/h + 4*Real.log (h+2) - Real.log 4 - 0.5/(h-1)

theorem log_normal (a : t ∈ Ico (0:ℝ) 1) (i : 0 < t) :
    -(0.5/(Cap.depth t-1)) ≤ Real.log t := by
  have q := depth_pos a
  have h := inv_mul_cancel₀ (inv_pos.mp q).ne'
  change Cap.depth t * (1-t^2) = 1 at h
  have w : Cap.depth t * t^2 = Cap.depth t - 1 := by linarith only [h]
  have m : (Cap.depth t)/(Cap.depth t-1) = (t^2)⁻¹ := by
    rw [← w]; field_simp
  have z := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos i 2))
  rw [Real.log_inv,Real.log_pow,← m,show Cap.depth t / (Cap.depth t-1) =
    1 + 1 / (Cap.depth t-1) from by
      have r := mul_pos q (pow_pos i 2)
      rw [← w]
      field_simp
      linarith only [h]] at z
  push_cast at z
  rw [div_eq_mul_inv] at z ⊢
  linarith only [z]

theorem log_floor (g : Geometry O f z₀ p n r t L) (m : MeasurableSet O)
    (q : 0 < fraction r O z₀) (h : 1.6 ≤ Cap.depth t) :
    floor (Cap.depth t) ≤ 30 - Real.log (fraction r O z₀) := by
  have i : 0 < t := by
    rcases g.depth.1.eq_or_lt with a|a
    · norm_num [Cap.depth,← a] at h
    exact a
  have c := log_fraction g m q i
  have u := log_normal g.depth i
  unfold floor
  rw [show 4 / Cap.depth t = 4 * (1-t^2) from by rw [Cap.depth,div_eq_mul_inv,inv_inv]]
  linarith only [u,c]

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
