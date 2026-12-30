/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureContinuity

/-! # Approximate input stability for the integrated angular response -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

def transferCost (q L T : ℝ) := T * (‖slow q L‖ + ‖current q L‖)

theorem transferCost_nonneg (q L : ℝ) (u : 0 ≤ T) : 0 ≤ transferCost q L T := by
  unfold transferCost
  positivity

theorem fast_contraction (q L : ℝ) (h : 0 ≤ s) :
    ‖fast q L s‖ ≤ ‖current q L‖ :=
  (fast_bound q L h).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gap_pos L).le) h)))

theorem consistent_bound (m : Consistent d₀ X (T+1) η) (h : Profile (forced X))
    (u : s ∈ Icc (0:ℝ) T) : ‖source d₀ s - trialSource X s‖ ≤ η := by
  have j := m s ⟨u.1,u.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have a := j.congr (EventuallyEq.rfl.sub (pack_ae (h.test s).mem).symm)
  rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub ..)]
  exact a.le

theorem approximation_gap (m : Consistent d₀ X (T+1) η) (h : Profile (forced X))
    (p : 0 < η) (u : s ∈ Icc (0:ℝ) T) :
    ‖slopeAt d₀ s - correction (slow (chargeUnit ε) L) (fast (chargeUnit ε) L)
      (trialSource X) s‖ ≤ transferCost (chargeUnit ε) L T * η := by
  let q := chargeUnit ε
  let C := ‖slow q L‖ + ‖current q L‖
  have i := kernel_integrable d₀ ((source_cont d₀).mono (show Icc (0:ℝ) s ⊆ Ici 0 from fun _ k => k.1))
  have j := kernel_integrable d₀ (s:=s) (P:=trialSource X) h.strong.continuousOn
  rw [slopeAt,correction,correction,← integral_sub i j]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C*η) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t w
    have r := consistent_bound d₀ m h (show t ∈ Icc (0:ℝ) T from ⟨w.1.le,w.2.trans u.2⟩)
    rw [add_sub_add_comm,← map_sub,← map_sub]
    refine (norm_add_le ..).trans ?_
    unfold C
    rw [add_mul]
    exact add_le_add (((slow q L).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left r (norm_nonneg _)))
      (((fast q L (s-t)).le_of_opNorm_le (fast_contraction q L (sub_nonneg.mpr w.2)) _).trans
        (mul_le_mul_of_nonneg_left r (norm_nonneg _)))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le u.1,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.2
    (show 0 ≤ C from add_nonneg (norm_nonneg _) (norm_nonneg _))) p.le


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
