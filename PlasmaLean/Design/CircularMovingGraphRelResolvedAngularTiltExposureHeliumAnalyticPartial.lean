/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticPower

/-! # Partial sums on each angular frequency -/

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


namespace Helium

variable {r : Species.Momentum → ℝ} {R : ℝ}

def term (m : Mask r R) (X : PhaseHilbert) (s : ℝ) (n : ℕ) : PhaseHilbert :=
  (n.factorial:ℝ)⁻¹ • (((-s) • m.transform)^n) X

theorem partial_ae (m : Mask r R) (X : PhaseHilbert) (s : ℝ) (n : ℕ) :
    ⇑(∑ j ∈ Finset.range n, term m X s j) =ᵐ[Species.ν] fun z =>
      (∑ j ∈ Finset.range n, (j.factorial:ℝ)⁻¹ • (-r z.2 * s)^j) * X z := by
  have h (j : ℕ) : ⇑(term m X s j) =ᵐ[Species.ν]
      fun z => ((j.factorial:ℝ)⁻¹ • (-r z.2 * s)^j) * X z := by
    refine (Lp.coeFn_smul ..).trans ?_
    filter_upwards [power_ae m X s j] with z k
    rw [Pi.smul_apply,k,smul_eq_mul,smul_eq_mul,mul_assoc]
  filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (term m X s),ae_all_iff.mpr h] with z j k
  rw [j,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => k i

end Helium

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
