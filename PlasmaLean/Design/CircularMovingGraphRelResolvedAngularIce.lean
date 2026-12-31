/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularNormalizer

/-! # Continuous extension of the cooling scale and its logarithmic slope -/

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

variable {D : Matched.Seed} {j y : Space} {m l a : ℝ}

namespace Reciprocal


/-- The cooling scale on positive fractions with its one-sided value at
the vacuum. The launch packets themselves use the harmless placeholder
`cold 0 = 1` where their amplitudes are zero. -/
def ice (t : ℝ) := if t = 0 then 0 else cold t

theorem ice_pos_eq {t : ℝ} (q : 0 < t) : ice t = cold t := by simp [ice,q.ne']

theorem ice_agrees {t : ℝ} (q : 0 < t) : ice =ᶠ[𝓝 t] cold := by
  filter_upwards [Ioi_mem_nhds q] with y h
  exact ice_pos_eq h

theorem ice_pos {t : ℝ} (q : t ∈ Ioc (0:ℝ) 1) : 0 < ice t := by
  rw [ice_pos_eq q.1]
  exact (cold_range (Ioc_subset_Icc_self q)).1

theorem ice_smooth {t : ℝ} (q : t ∈ Ioc (0:ℝ) 1) : ContDiffAt ℝ ∞ ice t := by
  apply ContDiffAt.congr_of_eventuallyEq _ (ice_agrees q.1)
  have a : ContDiffAt ℝ ∞ slow t :=
    contDiffAt_const.sub ((contDiffAt_const.mul smooth_switch.contDiffAt).mul
      (contDiffAt_id.log q.1.ne'))
  have p := zero_lt_one.trans_le (slow_range (Ioc_subset_Icc_self q)).1
  exact (a.inv p.ne').pow 6

theorem ice_limit : Tendsto ice (𝓝[>] 0) (𝓝 0) := by
  apply Velocity.scale_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with y h
  exact (ice_pos_eq h).symm

theorem ice_cont : ContinuousOn ice (Icc (0:ℝ) 1) := by
  intro t h
  rcases eq_or_lt_of_le h.1 with i | i
  · subst t
    have c : ContinuousWithinAt ice (Ioi 0) 0 := by
      rw [ContinuousWithinAt,show ice 0 = 0 by simp [ice] ]
      exact ice_limit
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rwa [show Ici (0:ℝ) = insert 0 (Ioi 0) by ext t; simp [le_iff_eq_or_lt,eq_comm],continuousWithinAt_insert_self]
  exact (ice_smooth ⟨i,h.2⟩).continuousAt.continuousWithinAt

theorem log_slope :
    Tendsto (fun t => t * deriv ice t / ice t) (𝓝[>] 0) (𝓝 0) := by
  apply (show Tendsto (fun t : ℝ => 1 / 5 * (1 - 1 / 30 * Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0)
    from by simpa using Velocity.inverse_zero.const_mul ((5:ℝ)⁻¹)).congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with t h
  have p : 0 < 1 - 1 / 30 * Real.log t := sub_pos.mpr
    (by linarith only [Real.log_nonpos h.1.le (h.2.le.trans (by norm_num))])
  rw [(ice_agrees h.1).deriv_eq,(Velocity.scale_derivative h).deriv,
    ice_pos_eq h.1,cold_low h.2.le]
  have q := h.1
  field_simp

end Reciprocal

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
