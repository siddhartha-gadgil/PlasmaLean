/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Projection

/-! # Strong Fourier approximation for all square-integrable heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f g : Label}

theorem square_approx (f : Label) (S : Finset FaceMode) : Square (approx f S) :=
  mem (smooth S f).continuous 2

theorem bessel (hf : Square f) (S : Finset FaceMode) :
    (2*π)^2 * ∑ k ∈ S, ‖loadCoeff f k‖^2 ≤ mass f := by
  have a := mass_nonneg (approx f S - f)
  rw [mass_error S hf] at a
  apply le_trans _ (sub_nonneg.mp a)
  rw [mass_approx]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_modes S) fun _ _ _ => sq_nonneg _) (sq_nonneg _)

theorem approx_continuous (c : Continuous f) :
    Tendsto (fun S => mass (approx f S - f)) atTop (𝓝 0) := by
  have h := (show Tendsto (fun S : Finset FaceMode => ∑ k ∈ S, ‖loadCoeff f k‖^2)
      atTop (𝓝 (Load.traceMass f)) from Load.trace_sum c).comp modes_top
  have e : mass f = (2*π)^2 * Load.traceMass f := by
    rw [mass,← cell_eq (v:=fun q => f q ^ 2) (c.pow 2)]
    exact Load.trace_parseval f
  have u := (tendsto_const_nhds (x := mass f)).sub (h.const_mul ((2*π)^2))
  rw [← e,sub_self] at u
  simp_rw [mass_error _ (mem c 2),mass_approx]
  exact u

theorem mass_sub_comm (f g : Label) : mass (f-g) = mass (g-f) := by
  unfold mass
  apply integral_congr_ae
  filter_upwards with q
  exact sub_sq_comm _ _

/-- The unweighted L² approximation uses density. The magnetic tests on
the approximants will be established separately. -/
theorem approx_limit (h : Square f) :
    Tendsto (fun S => mass (approx f S - f)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun _ =>
    hx.trans_le (mass_nonneg _),?_⟩
  intro ε pe
  obtain ⟨g,c,small⟩ := dense h (show 0 < ε/4 by positivity)
  filter_upwards [(approx_continuous c).eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity))] with S hs
  have k := mem c 2
  have b := mass_sub_le ((square_approx (f-g) S).sub (h.sub k))
    (k.sub (square_approx g S))
  rw [mass_error S (h.sub k),mass_sub_comm g,approx_sub S h k,show
    (approx f S - approx g S - (f-g)) - (g - approx g S) = approx f S - f by abel] at b
  exact b.trans_lt (by linarith only [small,hs,mass_nonneg (approx f S-approx g S)])

theorem converges (h : Square f) :
    Tendsto (fun S => (square_approx f S).toLp (approx f S)) atTop (𝓝 (h.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have a := (approx_limit h).sqrt
  rw [sqrt_zero] at a
  apply a.congr'
  refine Eventually.of_forall fun S => ?_
  dsimp only
  rw [← norm_sq ((square_approx f S).sub h),MemLp.toLp_sub (square_approx f S) h,
    sqrt_sq (norm_nonneg _)]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
