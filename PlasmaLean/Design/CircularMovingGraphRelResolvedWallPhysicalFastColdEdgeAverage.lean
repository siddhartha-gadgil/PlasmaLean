/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdEdgeVirial

/-! # The smaller cap gradient envelope in the physical domain -/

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

theorem probe_cost (g : Geometry O f z₀ p n r t L) (e : y₀ ∈ O) :
    r * ‖fderiv ℝ (Mollifier.density r) (z₀-y₀)‖ +
      priceFactor t * fieldDiv (probe z₀ p n r L) y₀ ≤
      (envelope (Cap.depth t)) * Mollifier.density r (z₀-y₀) := by
  rw [probe_div]
  by_cases j : y₀ ∈ ball z₀ r
  · have a := power g e j
    have i := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.div_bound j) (Mollifier.nonneg g.radius (z₀-y₀)))
      (positive g.depth).le
    have n := mul_nonneg (depth_pos g.depth).le (Mollifier.nonneg g.radius (z₀-y₀))
    unfold priceFactor at *
    unfold envelope
    linarith only [a,i,n]
  have h : r ≤ ‖z₀-y₀‖ := by rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt j
  simp [kernel_jet_zero g.radius h,Mollifier.zero g.radius h]

theorem gradient_cost (g : Geometry O f z₀ p n r t L) (l : Level b f)
    (j : VectorGauss b f) :
    r * ‖gradient (fraction r O) z₀‖ ≤
      (envelope (Cap.depth t)) * fraction r O z₀ := by
  have a := probe_regular z₀ p n r L
  let V := probe z₀ p n r L
  have i : 0 ≤ ∫ y in O, fieldDiv V y := by
    rw [j V a,neg_nonneg]
    apply integral_nonpos_of_ae
    filter_upwards [l.support] with y e
    rw [show V y = Mollifier.density r (z₀-y) • vector p n L y from rfl,
      real_inner_smul_left]
    by_cases h : y ∈ ball z₀ r
    · exact mul_nonpos_of_nonneg_of_nonpos (Mollifier.nonneg g.radius _) (g.boundary e h)
    rw [Mollifier.zero g.radius (show r ≤ ‖z₀-y‖ from by
      rw [← dist_eq_norm,dist_comm]; exact le_of_not_gt h),zero_mul]
    exact le_rfl
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr b.regular.bd.measure_lt_top.ne
  have s : IntegrableOn (fieldDiv V) O :=
    ((continuous_fieldDiv a).continuousOn.integrableOn_compact
      b.regular.bd.isCompact_closure).mono_set subset_closure
  have m := integrable_shift (μ:=volume.restrict O)
    (contDiff_infty_iff_fderiv.mp (Mollifier.smooth r)).2.continuous
    ((Mollifier.compact g.radius).fderiv ℝ) z₀
  have w := setIntegral_mono_on ((m.norm.const_mul r).add (s.const_mul (priceFactor t)))
    (((Mollifier.shift g.radius z₀).integrableOn (s:=O)).const_mul
      (envelope (Cap.depth t))) b.regular.op.measurableSet
      (fun _ e => probe_cost g e)
  simp only [Pi.add_apply] at w
  rw [integral_add (m.norm.const_mul r) (s.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at w
  rw [gradient,LinearIsometryEquiv.norm_map]
  unfold fraction mass
  rw [(derivative_average (Mollifier.smooth r) (Mollifier.compact g.radius) z₀).fderiv]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) g.radius.le).trans ?_
  exact (le_add_of_nonneg_right (mul_nonneg (positive g.depth).le i)).trans w

end EdgePrice

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
