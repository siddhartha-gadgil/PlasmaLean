/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeBarrier

/-! # Volume and log transformation for the shifted barrier -/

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

theorem Geometry.volume_shifted (g : Geometry O f z₀ p n r t L) (h : MeasurableSet O)
    (i : 0 < t) :
    fraction r O z₀ ≤
      Real.pi * Mollifier.factor / (1.996*t) * Real.exp (-(Cap.depth t - 4*(1-t^2))) / (Cap.depth t + 2)^4 := by
  let d := Cap.depth t + 2
  have q : 0 < d := add_pos (depth_pos g.depth) zero_lt_two
  let a := 2*t*d^2
  let b₀ := 0.998*d^2
  have m : 0 < a := by unfold a; positivity
  have k : 0 < b₀ := by unfold b₀; positivity
  obtain ⟨v,w⟩ := cover_shift g.unit m k g.radius p
  let C := Mollifier.factor/r^3 * Real.exp (-(Cap.depth t - 4*(1-t^2)))
  have pos : 0 < C := mul_pos (div_pos factor_pos (pow_pos g.radius 3)) (Real.exp_pos _)
  have l := v.const_mul C
  have s := setIntegral_mono_on (Mollifier.shift g.radius z₀).integrableOn l.integrableOn h (Geometry.shifted g)
  refine s.trans ((setIntegral_le_integral l (ae_of_all _ (fun y =>
    mul_nonneg pos.le (cover_nonneg _ _ _ _)))).trans_eq ?_)
  rw [integral_const_mul,w]
  have j := g.radius
  change C * (r^3*(Real.pi/b₀ * a⁻¹)) = Real.pi * Mollifier.factor /
    (1.996*t) * Real.exp (-(Cap.depth t - 4*(1-t^2))) / d^4
  unfold a b₀ C
  field_simp
  ring

theorem log_fraction (g : Geometry O f z₀ p n r t L) (m : MeasurableSet O)
    (q : 0 < fraction r O z₀) (i : 0 < t) :
    Real.log (fraction r O z₀) + Real.log t + 4*Real.log (Cap.depth t+2) ≤
      Real.log 4 - (Cap.depth t-4*(1-t^2)) := by
  have h := add_pos (depth_pos g.depth) zero_lt_two
  have s : fraction r O z₀ * t * (Cap.depth t+2)^4 ≤
      4 * Real.exp (-(Cap.depth t-4*(1-t^2))) := by
    rw [mul_right_comm]
    have j := (le_div_iff₀ (pow_pos h 4)).mp (Geometry.volume_shifted g m i)
    refine (mul_le_mul_of_nonneg_right j i.le).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right factor_bound i.le,i]
  have k := Real.log_le_log (by positivity) s
  rw [Real.log_mul (mul_pos q i).ne' (pow_pos h 4).ne',Real.log_mul q.ne' i.ne',
    Real.log_pow,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at k
  push_cast at k
  exact k

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
