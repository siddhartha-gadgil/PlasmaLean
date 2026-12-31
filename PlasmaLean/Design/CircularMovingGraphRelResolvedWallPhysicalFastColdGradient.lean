/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdJet
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdNormalize

/-! # Explicit gradient control by the local occupied volume fraction -/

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

variable {O : Set Space} {z₀ : Space} {A Θ : ℝ}

/-- Integrate the tangent-line majorant on the true subregion and charge
only the constant remainder to the whole averaging ball. -/
theorem gradient_major (b : Bornology.IsBounded O) (p : 0 < r) (a : 2 ≤ A)
    (z : Space) :
    r * ‖gradient (fraction r O) z‖ ≤
      2 * (A^2-2*A) * fraction r O z + 4*A * (Mollifier.upper * Real.exp (-A)) := by
  let _ : IsFiniteMeasure (volume.restrict O) :=
    isFiniteMeasure_restrict.mpr b.measure_lt_top.ne
  let U := 4*A * Real.exp (-A) * (Mollifier.factor/r^3)
  let g := (ball z r).indicator (fun _ => U)
  have j : Integrable g :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have k : ∀ y, 0 ≤ g y := by
    intro y
    have h := factor_pos
    have l : 0 < A := by linarith
    exact indicator_nonneg (fun _ _ => by unfold U; positivity) _
  have cost (y : Space) :
      r * ‖fderiv ℝ (Mollifier.density r) (z-y)‖ ≤
        2 * (A^2-2*A) * Mollifier.density r (z-y) + g y := by
    by_cases h : y ∈ ball z r
    · have d : ‖z-y‖ < r := by rwa [← dist_eq_norm,dist_comm]
      rw [show g y = U from indicator_of_mem h _]
      exact kernel_major p (by linarith) d
    · have d : r ≤ ‖z-y‖ := by
        rw [← dist_eq_norm,dist_comm]
        exact le_of_not_gt h
      rw [kernel_jet_zero p d,Mollifier.zero p d,norm_zero,mul_zero,mul_zero,zero_add]
      exact k y
  have ig : ∫ y in O, g y ≤ 4*A * (Mollifier.upper * Real.exp (-A)) := by
    refine (setIntegral_le_integral j (ae_of_all _ k)).trans_eq ?_
    unfold g U
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,
      Measure.addHaar_real_ball _ z p.le,Mollifier.dimension,Mollifier.upper]
    field_simp
  have l := integrable_shift (μ:=volume.restrict O)
    (contDiff_infty_iff_fderiv.mp (Mollifier.smooth r)).2.continuous
    ((Mollifier.compact p).fderiv ℝ) z
  have e := ((Mollifier.shift p z).integrableOn (s:=O)).const_mul (2 * (A^2-2*A))
  rw [gradient,LinearIsometryEquiv.norm_map]
  unfold fraction mass
  rw [(derivative_average (Mollifier.smooth r) (Mollifier.compact p) z).fderiv]
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) p.le).trans
  rw [← integral_const_mul]
  refine (integral_mono (l.norm.const_mul r) (e.add j.integrableOn) cost).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add e j.integrableOn,integral_const_mul]
  exact add_le_add le_rfl ig

/-- The hypothesis allows bounding an inner fraction by any larger one,
so both current sheets can use the same cooling scale. -/
theorem gradient_mass (b : Bornology.IsBounded O) (p : 0 < r) (a : 2 ≤ A)
    (m : fraction r O z₀ ≤ Θ) (h : Mollifier.upper * Real.exp (-A) ≤ Θ) :
    r * ‖gradient (fraction r O) z₀‖ ≤ 2*A^2 * Θ := by
  refine (gradient_major b p a z₀).trans ?_
  have l := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*(A^2-2*A) from by nlinarith)
  have k := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*A from by linarith)
  linarith only [l,k]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
