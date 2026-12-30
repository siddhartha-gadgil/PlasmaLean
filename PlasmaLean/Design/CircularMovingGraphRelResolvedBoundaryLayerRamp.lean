/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerCurrent

/-! # A quantitative retarded current estimate for the Maxwell response -/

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


theorem ramp_estimate {G : ℝ → MaxwellGroup.State} (ht : 0 < t)
    (i : IntervalIntegrable G volume 0 t)
    (a : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t), ‖s⁻¹ • G s - A‖ ≤ K) :
    ‖(t^2)⁻¹ • (∫ s in (0:ℝ)..t, G s) - (2:ℝ)⁻¹ • A‖ ≤ K/2 := by
  have k : ∀ᵐ s, s ∈ Ioc 0 t → ‖G s - s • A‖ ≤ K*s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp a] with s h hs
    have ps := hs.1
    have l : ‖s • (s⁻¹ • G s - A)‖ ≤ s * K := by
      rw [norm_smul,Real.norm_of_nonneg ps.le]
      exact mul_le_mul_of_nonneg_left (h hs) ps.le
    rwa [smul_sub,smul_inv_smul₀ ps.ne',mul_comm s] at l
  have b := intervalIntegral.norm_integral_le_of_norm_le ht.le k
    ((continuous_const.mul continuous_id').intervalIntegrable _ _)
  have ia : IntervalIntegrable (fun z : ℝ => z • A) volume 0 t :=
    (continuous_id'.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i ia,
    intervalIntegral.integral_smul_const,intervalIntegral.integral_const_mul,
    integral_id] at b
  have m : (2:ℝ)⁻¹ • A = (t^2)⁻¹ • (((t^2 - 0^2)/2) • A) := by
    rw [smul_smul]
    congr 1
    field_simp
    ring
  rw [m,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (t^2)⁻¹)).trans_eq
  field_simp
  ring

theorem retarded_estimate (ht : 0 < t) (i : Integrable I)
    (h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖free (t-s) (s⁻¹ • (I s - V)) - B‖ ≤ K) :
    ‖(t^2)⁻¹ • forced 0 (fun s => -I s - -V) t - (2:ℝ)⁻¹ • (-B)‖ ≤ K/2 := by
  have a := back_int (g:=fun s => -I s - -V) (t:=t)
    (i.neg.intervalIntegrable.sub intervalIntegrable_const)
  have j : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t),
      ‖s⁻¹ • free (-s) (-I s - -V) - free (-t) (-B)‖ ≤ K := by
    filter_upwards [h] with s u
    rw [← (free t).norm_map,map_sub,free_smul,← MaxwellGroup.group,← MaxwellGroup.group,
      add_neg_cancel,free_zero,← neg_sub',map_neg,smul_neg,← neg_sub',norm_neg,
      ← free_smul,← sub_eq_add_neg]
    exact u
  have b := ramp_estimate ht a j
  rw [← (free t).norm_map,map_sub,free_smul,free_smul,← MaxwellGroup.group,
    add_neg_cancel,free_zero] at b
  rw [forced,interaction,zero_add]
  exact b

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
