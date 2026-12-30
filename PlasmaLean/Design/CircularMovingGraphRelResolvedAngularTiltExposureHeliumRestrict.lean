/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAsh

/-! # Only deuterium, tritium, electrons and fast helium contribute at release -/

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

open Rel.Transfer Rel.Kernel.Local.Reaction

variable {f g : Species.Momentum → ℝ} {R R' : ℝ}

theorem read_ext (d : BalancedPulse b W S w Λ L F hi rate)
    (m : Mask f R) (n : Mask g R')
    (k : ∀ y : Species.Momentum, y.1 ≠ 3 → y.1 ≠ 5 → f y = g y) :
    read (chargeUnit ε) L f (source d 0) = read (chargeUnit ε) L g (source d 0) := by
  refine Lp.ext ((toCurrent_eq _ _ (m.mem _)).trans (EventuallyEq.trans ?_
    (toCurrent_eq _ _ (n.mem _)).symm))
  filter_upwards [ash d] with z a
  unfold currentPart
  apply integral_congr_ae
  filter_upwards [a] with y u
  by_cases i : y.1 = 3
  · rw [u i,mul_zero,mul_zero]
  by_cases j : y.1 = 5
  · have w : cutoffWeight (chargeUnit ε) L y = 0 := by
      rcases y with ⟨l,p⟩
      change l = 5 at j
      subst l
      exact neutron _ _ _
    rw [w,smul_zero,smul_zero]
  rw [k y i j]

theorem read_const (d : BalancedPulse b W S w Λ L F hi rate) (m : Mask f R)
    (r : ℝ) (k : ∀ y : Species.Momentum, y.1 ≠ 3 → y.1 ≠ 5 → f y = r) :
    read (chargeUnit ε) L f (source d 0) = r • current (chargeUnit ε) L (source d 0) := by
  have j : Mask (fun _ => r) |r| := ⟨measurable_const,fun _ => le_rfl⟩
  rw [read_ext d m j k]
  exact read_mul (chargeUnit ε) L r (Lp.memLp (source d 0))

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
