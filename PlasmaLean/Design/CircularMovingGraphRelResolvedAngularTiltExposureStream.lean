/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureScale

/-! # Transport and time differentiation in scaled variables -/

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

theorem witness_speed (h : Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (z : Species.Phase) :
    HasDerivAt (fun t => eval (witness d₀ y X γ) t z)
      ((speedAt d₀ y (s+γ) + (forced X (y*(s+γ)) + lap (X (y*(s+γ))))) z) s := by
  let r := y*(s+γ)
  have v := (speed_ode x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (clock y) (s+γ) z).comp_add_const s γ
  have m : HasDerivAt (fun t => y*(t+γ)) y s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const γ).const_mul y
  have j := (((h.time z).differentiable (by simp) r).hasDerivAt.comp s m).const_mul y⁻¹
  rw [mul_comm _ y,inv_mul_cancel_left₀ q.ne'] at j
  rw [Pi.add_apply,Pi.add_apply,forced,sub_add_cancel]
  apply (v.add j).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds u] with t ht
  rw [witness_eval _ p (Ioo_subset_Icc_self ht)]
  rfl

theorem witness_stream (h : Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field) :
    let r := y*(s+γ)
    let A := advect (chargeUnit ε) (D.val s) (H.val s)
    eval (stream masses (charges (chargeUnit ε)) D H (witness d₀ y X γ)) s =
      speedAt d₀ y (s+γ) + (forced X r + lap (X r)) +
        (A (moving d₀ y (s+γ)) + y⁻¹ • A (X r)) := by
  intro r A
  rw [stream_split (witness_smooth d₀ h p q.le) (witness_speed d₀ h p q u),
    witness_eval d₀ p (Ioo_subset_Icc_self u),corrected]
  exact congrArg (_ + ·)
    (advect_linear (angular_test d₀.profile.data (primary_pos q.le) (add_pos u.1 p))
      (h.test r) _ _ _ _)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
