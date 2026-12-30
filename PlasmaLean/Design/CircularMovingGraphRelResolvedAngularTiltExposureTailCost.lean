/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailExpansion

/-! # Uniform transfer of a small Hilbert-space error to measured energies -/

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

variable {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {U V Z W : H} {Q : H →L[ℝ] J} {a D C : ℝ}

omit [NormedSpace ℝ H] in
theorem square_error (p : ‖U - V‖ ≤ D) (q : ‖V‖ ≤ C) :
    |‖U‖^2 - ‖V‖^2| ≤ D*(2*C+D) := by
  have k := (abs_norm_sub_norm_le U V).trans p
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  apply mul_le_mul k _ (by positivity) ((abs_nonneg _).trans k)
  linarith only [(abs_le.mp k).2,q]

theorem clm_norm (h : ‖Q‖ ≤ 1) (v : H) : ‖Q v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using Q.le_of_opNorm_le h v

theorem project_error (h : ‖Q‖ ≤ 1) (p : ‖U-V‖ ≤ D) (q : ‖V‖ ≤ C) :
    |‖Q U‖^2 - ‖Q V‖^2| ≤ D*(2*C+D) :=
  square_error (by rw [← map_sub]; exact (clm_norm h _).trans p) ((clm_norm h _).trans q)

theorem cost (Z V W : H) (p : 1 ≤ s) :
    ‖(s^2/2) • Z + s • V + W‖ ≤ s^2*(‖Z‖ + ‖V‖ + ‖W‖) := by
  have j : 0 ≤ s := zero_le_one.trans p
  refine (norm_add_le ..).trans ?_
  rw [mul_add,mul_add]
  apply add_le_add
  · refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg j,
      Real.norm_of_nonneg (by positivity : 0 ≤ s^2/2)]
    exact add_le_add (mul_le_mul_of_nonneg_right (half_le_self (sq_nonneg _)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_self_pow₀ p (by decide : 2 ≠ 0)) (norm_nonneg _))
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ p)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
