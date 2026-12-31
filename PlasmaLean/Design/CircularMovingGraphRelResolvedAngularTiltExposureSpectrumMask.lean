/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMask

/-! # Strong continuity of the velocity response with respect to bounded masks -/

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
namespace Spectrum

theorem transform_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Species.Momentum → ℝ} {g : Species.Momentum → ℝ} (a : ∀ i, Mask (f i) 1)
    (b : Mask g 1) (h : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z))) (X : PhaseHilbert) :
    Tendsto (fun i => (a i).transform X) l (𝓝 (b.transform X)) := by
  let Y i (z : Species.Phase) := f i z.2 * X z
  let Z (z : Species.Phase) := g z.2 * X z
  let F i (z : Species.Phase) := (Y i z - Z z)^2
  have lim : Tendsto (fun i => ∫ z, F i z ∂Species.ν) l (𝓝 0) := by
    rw [← integral_zero Species.Phase ℝ (μ := Species.ν)]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 4*(X z)^2)
    · exact Eventually.of_forall fun i =>
        (((a i).mem X).sub (b.mem X)).integrable_sq.aestronglyMeasurable
    · filter_upwards with i
      filter_upwards with z
      have y : |Y i z - Z z| ≤ 2 * |X z| := by
        unfold Y Z
        rw [← sub_mul,abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans
          ((add_le_add ((a i).bd _) (b.bd _)).trans_eq (by norm_num))) (abs_nonneg _)
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      refine (sq_le_sq.mpr (y.trans (le_abs_self _))).trans_eq ?_
      rw [mul_pow,sq_abs]
      ring
    · exact (Lp.memLp X).integrable_sq.const_mul _
    filter_upwards with z
    simpa only [F,Y,Z,sub_self,zero_pow (by norm_num : 2 ≠ 0)] using
      (((h z.2).mul_const (X z)).sub_const (g z.2*X z)).pow 2
  have w : Tendsto (fun i => ‖(a i).transform X - b.transform X‖^2) l (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards with i
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((a i).transform X) (b.transform X),
      (a i).ae X,b.ae X] with z u v w
    rw [real_inner_self_eq_norm_sq,u,Pi.sub_apply,v,w,Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt

theorem joint_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Species.Momentum → ℝ} {g : Species.Momentum → ℝ} (a : ∀ i, Mask (f i) 1)
    (b : Mask g 1) (h : ∀ z, Tendsto (fun i => f i z) l (𝓝 (g z)))
    {X : ι → PhaseHilbert} {Y : PhaseHilbert} (c : Tendsto X l (𝓝 Y)) :
    Tendsto (fun i => (a i).transform (X i)) l (𝓝 (b.transform Y)) := by
  have m := transform_limit a b h Y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := (tendsto_iff_norm_sub_tendsto_zero.mp c).add
    (tendsto_iff_norm_sub_tendsto_zero.mp m)
  rw [add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => norm_nonneg _)
  intro i
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((a i).transform Y) _).trans
  apply add_le_add_left
  rw [← map_sub]
  simpa only [one_mul] using (a i).bound (X i-Y)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
