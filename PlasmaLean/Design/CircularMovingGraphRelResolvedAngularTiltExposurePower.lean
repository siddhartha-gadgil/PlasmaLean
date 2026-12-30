/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureAdd

/-! # The angular Laplacian lowers powers of a linear form by two -/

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


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

theorem deriv_twice {f : ℝ → ℝ} (h : ContDiff ℝ 2 f) (n : ℕ) :
    deriv (deriv (fun t => f t ^ n)) 0 =
      n * f 0 ^ (n-1) * deriv (deriv f) 0 +
      n * ((n-1 : ℕ) : ℝ) * f 0 ^ (n-2) * (deriv f 0)^2 := by
  have d (t : ℝ) := h.differentiable (by norm_num) t
  have u : deriv (fun t => f t ^ n) =
      fun t => n * f t ^ (n-1) * deriv f t :=
    funext fun t => deriv_pow (d t) n
  rw [u]
  refine (((((d 0).hasDerivAt.pow (n-1)).const_mul (n:ℝ)).mul
    (Lap.differentiable_deriv h.contDiffAt).hasDerivAt).deriv).trans ?_
  rw [Pi.pow_apply,Nat.sub_sub]
  ring

def eigen (n : ℕ) : ℝ := n*((n:ℝ)+1)

def lower (n : ℕ) (b p : Space) : ℝ :=
  n * ((n-1 : ℕ) : ℝ) * (‖p‖^2 * ‖b‖^2)

theorem powers (u : ℝ) (n : ℕ) :
    n * u^(n-1) * (-(2:ℝ)*u) +
    n * ((n-1 : ℕ) : ℝ) * u^(n-2) * (-u*u) = -(eigen n)*u^n := by
  unfold eigen
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 =>
    rw [show n+2-1 = n+1 by omega,show n+2-2 = n by omega,pow_succ u (n+1),pow_succ u n]
    push_cast
    ring

theorem lap_power (f : Space → ℝ) (p b : Space) (n : ℕ) (a : ℝ)
    (h : ∀ u : Space, ‖u‖ = ‖p‖ → f u = a * ⟪u,b⟫^n) :
    Bath.AngleTest.lap f p = a *
      (lower n b p * ⟪p,b⟫^(n-2) - eigen n * ⟪p,b⟫^n) := by
  have e (i : Fin 3) :
      deriv (deriv (curve f i p)) 0 = a *
      (n * ⟪p,b⟫ ^ (n-1) * deriv (deriv (curve (linear b) i p)) 0 +
      n * ((n-1 : ℕ) : ℝ) * ⟪p,b⟫ ^ (n-2) * (rot i (linear b) p)^2) := by
    have w : curve f i p = fun t => a * curve (linear b) i p t ^ n := by
      ext t
      exact h _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (Bath.turn_norm_sq t (i,true) p))
    rw [w,deriv_const_mul_field',deriv_const_mul_field,deriv_twice
      (Bath.AngleTest.smooth ((linear_smooth b).of_le (by simp)) i p),Lap.zero]
    rfl
  rw [Bath.AngleTest.lap]
  simp_rw [e]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hsq : ∑ i, (rot i (linear b) p)^2 = ‖p‖^2 * ‖b‖^2 - ⟪p,b⟫ * ⟪p,b⟫ := by
    simp_rw [sq (rot _ _ _)]
    rw [Lap.axis_pair,real_inner_self_eq_norm_sq]
  rw [hsq,← Bath.AngleTest.lap,linear_lap]
  unfold lower
  linear_combination a * powers ⟪p,b⟫ n


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
