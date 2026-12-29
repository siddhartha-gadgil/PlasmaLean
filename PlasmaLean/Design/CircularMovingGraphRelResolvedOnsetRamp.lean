/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetInitial

/-! # First-order sources and the quadratic Maxwell response -/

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

/-- Integration at a right endpoint, retaining the coefficient 1/2.
The source needs only have an almost everywhere representative with
the stated limit, since the field is defined by a Bochner integral. -/
theorem integrate_ramp {G H : ℝ → MaxwellGroup.State}
    (i : ∀ t, IntervalIntegrable G volume 0 t)
    (j : G =ᵐ[volume.restrict (Ioc 0 10)] H)
    (a : Tendsto (fun s : ℝ => s⁻¹ • H s) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • ∫ s in (0:ℝ)..t, G s)
      (𝓝[>] 0) (𝓝 ((2:ℝ)⁻¹ • A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨δ,q,f⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (a (ball_mem_nhds _ p))
  have q' : 0 < δ := q
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 10 by norm_num),
    Ioc_mem_nhdsGT q'] with t ht u
  have pt := ht.1
  have k : ∀ᵐ s, s ∈ Ioc 0 t → ‖G s - s • A‖ ≤ ε*s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp j] with s h hs
    have ps := hs.1
    have v : dist (s⁻¹ • H s) A < ε := f ⟨ps,hs.2.trans u.2⟩
    rw [dist_eq_norm] at v
    rw [h (Ioc_subset_Ioc_right ht.2 hs),mul_comm ε]
    have l : ‖s • (s⁻¹ • H s - A)‖ ≤ s * ε := by
      rw [norm_smul,Real.norm_of_nonneg ps.le]
      exact mul_le_mul_of_nonneg_left v.le ps.le
    rwa [smul_sub,smul_inv_smul₀ ps.ne'] at l
  have b := intervalIntegral.norm_integral_le_of_norm_le pt.le k
    ((continuous_const.mul continuous_id').intervalIntegrable _ _)
  have ia : IntervalIntegrable (fun z : ℝ => z • A) volume 0 t :=
    (continuous_id'.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (i t) ia,
    intervalIntegral.integral_smul_const,intervalIntegral.integral_const_mul,
    integral_id] at b
  have m : (2:ℝ)⁻¹ • A = (t^2)⁻¹ • (((t^2 - 0^2)/2) • A) := by
    rw [smul_smul]
    congr 1
    field_simp
    ring
  rw [dist_eq_norm,m,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (t^2)⁻¹)).trans_lt
  field_simp
  nlinarith [mul_pos p (sq_pos_of_pos pt)]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
