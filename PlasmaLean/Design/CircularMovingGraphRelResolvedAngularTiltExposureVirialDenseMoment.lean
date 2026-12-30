/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseSpan

/-! # One differentiation in the ridge direction supplies the linear multipliers -/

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

namespace PolynomialPackets


variable (K : Set Species.Phase) [CompactSpace K]

theorem linear_closed (a : Coeff) (b c : Space) (n : ℕ) :
    linear K c * (coeff K a * linear K b ^ n) ∈ limits K := by
  let v := linear K c
  let u := linear K b
  have q : HasDerivAt (fun t : ℝ => u+t • v) v 0 :=
    ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u |>.congr_deriv (one_smul _ _)
  have m : HasDerivAt (fun t : ℝ => coeff K a * (u+t • v)^(n+1))
      (((n+1:ℕ):ℝ) • (linear K c * (coeff K a * linear K b ^ n))) 0 := by
    apply ((q.pow (n+1)).const_mul (coeff K a)).congr_deriv
    rw [zero_smul,add_zero,Algebra.smul_def,map_natCast]
    simp only [v,u,Nat.add_sub_cancel]
    ring
  apply ((limits K).smul_mem_iff (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)).mp
  apply derivative_in K _ m
  intro t
  unfold u v
  rw [← linear_add]
  exact member _ _ _ _

def multipliers : Subalgebra ℝ C(K,ℝ) where
  carrier := {g | ∀ f ∈ limits K, g*f ∈ limits K}
  algebraMap_mem' c := by
    intro f h
    rw [← Algebra.smul_def]
    exact (limits K).smul_mem c h
  add_mem' h j := by
    intro f u
    rw [add_mul]
    exact (limits K).add_mem (h f u) (j f u)
  mul_mem' h j := by
    intro f u
    rw [mul_assoc]
    exact h _ (j f u)
  one_mem' := by intro f h; rwa [one_mul]
  zero_mem' := by intro f _; rw [zero_mul]; exact (limits K).zero_mem

end PolynomialPackets

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
