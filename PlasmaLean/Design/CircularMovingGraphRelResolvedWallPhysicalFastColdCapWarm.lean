/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapWarmMass

/-! # Universal gradient estimate for the warm part of a transition -/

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

theorem half_variation (f : Space → ℝ) (j : Integrable f) (z : ∫ x, f x = 0)
    (m : MeasurableSet O) :
    2 * |∫ x in O, f x| ≤ ∫ x, |f x| := by
  have a := integral_add_compl m j
  rw [z] at a
  have e : (∫ x in Oᶜ, f x) = -(∫ x in O, f x) := by linarith only [a]
  have c := norm_integral_le_integral_norm (μ:=volume.restrict Oᶜ) f
  rw [e,norm_neg] at c
  rw [← integral_add_compl m j.abs]
  simpa only [Real.norm_eq_abs,two_mul] using
    add_le_add (norm_integral_le_integral_norm (μ:=volume.restrict O) f) c

theorem warm (a : 0 < r) (d : Bornology.IsBounded O) (m : MeasurableSet O) (z : Space) :
    r * ‖gradient (fraction r O) z‖ ≤ 1.289 := by
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr d.measure_lt_top.ne
  rw [gradient,LinearIsometryEquiv.norm_map,mul_comm,← le_div_iff₀ a]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v u
  have j := integrable_shift (μ:=volume.restrict O)
    (contDiff_infty_iff_fderiv.mp (Mollifier.smooth r)).2.continuous
    ((Mollifier.compact a).fderiv ℝ) z
  unfold fraction mass
  rw [(derivative_average (Mollifier.smooth r) (Mollifier.compact a) z).fderiv,
    ContinuousLinearMap.integral_apply j,Real.norm_eq_abs,le_div_iff₀ a]
  have q : ContDiff ℝ 1 (Mollifier.density r) := (Mollifier.smooth r).of_le (by simp)
  have i := (integral_sub_left_eq_self (fun x => fderiv ℝ (Mollifier.density r) x v)
    volume z).trans (integral_fderiv_eq_zero q (Mollifier.compact a) v)
  have k := half_variation _ ((jet_mem a v).comp_sub_left z) i m
  rw [integral_sub_left_eq_self (fun x => |fderiv ℝ (Mollifier.density r) x v|) volume z] at k
  linarith only [mul_le_mul_of_nonneg_left k a.le,directional a u]

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
