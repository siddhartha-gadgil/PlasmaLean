/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialValue

/-! # Strict positivity of the inverse-rate pressure at every gas point -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem row_positive (h : 0 < ε) {E : Space} (hn : ‖E‖ = 1)
    {z : Space} (p : 0 < gasFraction v w Λ z) : 0 < ⟪row d₀ E z,E⟫ := by
  have k := d₀.profile.data.prepared z
  obtain ⟨B,j,g⟩ := Tritium.directional k.physical (initial_scale d₀ z).1
    (lt_of_lt_of_le (mul_pos (by norm_num) p) (launch_trace_lower d₀ z))
  let f := fun p : Space => launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,1,p)
  have v : 0 < vv (masses 1) E f := j.trans_le (g E hn).1
  have u : ∃ p, f p * ⟪E,Average.V (masses 1) p⟫^2 ≠ 0 := by
    by_contra! e
    exact v.ne (integral_eq_zero_of_ae (ae_of_all _ e)).symm
  obtain ⟨p,w⟩ := u
  obtain ⟨a,b'⟩ := mul_ne_zero_iff.mp w
  have l : 0 < f p := lt_of_le_of_ne (d₀.initial.cap (z,1,p)).1 a.symm
  have m : 0 < resting d₀ (z,1,p) := by
    have m := l.trans_le (resting_bound d₀ (z,1,p)).2
    linarith only [m]
  have s : p ≠ 0 := by
    intro e
    simp [e,Average.V] at b'
  obtain ⟨c,b₁⟩ := diagonal_regular (resting_test d₀) (chargeUnit ε) E z
  rw [row,projection (resting_test d₀)]
  refine c.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x:=p) b₁ ?_ ?_
  · intro u
    rw [Pi.zero_apply,diagonal_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg ((resting_bound _ _).1.1)
      (by unfold delayWeight; positivity)) (charge_pos h).le) (sq_nonneg _)
  rw [diagonal_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero m.ne' (by unfold delayWeight; positivity))
    (charge_pos h).ne') b'

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
