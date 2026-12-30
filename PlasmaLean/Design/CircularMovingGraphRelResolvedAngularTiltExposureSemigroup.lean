/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureOperators

/-! # Continuity of tritium attenuation at zero exposure -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


def attenuation (L s : ℝ) :=
  (rate_mask L (le_max_left (0:ℝ) s)).transform

theorem attenuation_ae (L : ℝ) (X : PhaseHilbert) (u : 0 ≤ s) :
    ⇑(attenuation L s X) =ᵐ[Species.ν] fun z => rateMask L s z.2 * X z := by
  refine ((rate_mask L (le_max_left (0:ℝ) s)).ae X).trans ?_
  rw [max_eq_right u]

theorem attenuation_bound (L : ℝ) (X : PhaseHilbert) (u : 0 ≤ s) :
    ‖attenuation L s X‖ ≤ Real.exp (-gap L*s)*‖X‖ := by
  refine ((rate_mask L (le_max_left (0:ℝ) s)).bound X).trans_eq ?_
  rw [max_eq_right u]

theorem mask_unit (L : ℝ) (y : Species.Momentum) (u : 0 ≤ s) :
    |rateMask L s y| ≤ 1 :=
  ((rate_mask L u).bd y).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (gap_pos L).le) u))

theorem mask_cont (L : ℝ) (y : Species.Momentum) : Continuous (fun s => rateMask L s y) := by
  unfold rateMask
  split <;> fun_prop

theorem attenuation_cont (L : ℝ) (X : PhaseHilbert) :
    ContinuousOn (fun s => attenuation L s X) (Ici 0) := by
  intro s u
  let Y (t : ℝ) (z : Species.Phase) := rateMask L t z.2 * X z
  let f (t : ℝ) (z : Species.Phase) := (Y t z - Y s z)^2
  have c : ∀ y, Continuous (fun t => f t y) := by
    intro y
    exact (((mask_cont L y.2).mul continuous_const).sub continuous_const).pow 2
  have m (t : ℝ) (e : 0 ≤ t) := (rate_mask L e).mem X
  have lim : Tendsto (fun t => ∫ z, f t z ∂Species.ν)
      (𝓝[Ici 0] s) (𝓝 (∫ z, f s z ∂Species.ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 4*(X z)^2)
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact ((m _ h).sub (m _ u)).integrable_sq.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t h
      filter_upwards with z
      have y : |Y t z - Y s z| ≤ 2 * |X z| := by
        unfold Y
        rw [← sub_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans
          ((add_le_add (mask_unit L _ h) (mask_unit L _ u)).trans_eq (by norm_num)))
            (abs_nonneg _)
      unfold f
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      refine (sq_le_sq.mpr (y.trans (le_abs_self _))).trans_eq ?_
      rw [mul_pow,sq_abs]
      ring
    · exact (Lp.memLp X).integrable_sq.const_mul _
    filter_upwards with z
    exact (c z).continuousWithinAt
  have w : (∫ z, f s z ∂Species.ν) = 0 := by simp [f]
  rw [w] at lim
  have b : Tendsto (fun t => ‖attenuation L t X - attenuation L s X‖^2)
      (𝓝[Ici 0] s) (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t h
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (attenuation L t X) (attenuation L s X),
      attenuation_ae L X h,attenuation_ae L X u] with z l a b
    rw [real_inner_self_eq_norm_sq,l,Pi.sub_apply,a,b,Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using b.sqrt

theorem fast_cont (q L : ℝ) (X : PhaseHilbert) :
    ContinuousOn (fun s => fast q L s X) (Ici 0) :=
  (current q L).continuous.comp_continuousOn (attenuation_cont L X)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
