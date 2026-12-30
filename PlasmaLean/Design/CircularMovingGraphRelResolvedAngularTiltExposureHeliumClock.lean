/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveTiming
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumJoint

/-! # The common accuracy interval depends on tritium and newborn helium -/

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

/-- The two remaining rates once deuterium and electron rates are bounded. -/
def pairClock (α : Fin 6 → ℝ) := max (max 1 (α 1)) (α 4)

theorem pair_one (α : Fin 6 → ℝ) : 1 ≤ pairClock α :=
  le_max_of_le_left (le_max_left ..)

theorem early_le (R S : ℝ) (l : α 0 ≤ R) (r : α 2 ≤ R) :
    early S α ≤ max 1 (1+R+R) * pairClock α := by
  have n := pair_one α
  have k : 1 ≤ max 1 (1+R+R) := le_max_left ..
  have v := le_mul_of_one_le_left (zero_le_one.trans n) k
  have g : 1+α 0+α 2 ≤ max 1 (1+R+R) * pairClock α :=
    (show 1+α 0+α 2 ≤ 1+R+R by linarith).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (zero_le_one.trans k) n))
  have m : max (α 1) (α 4) ≤ pairClock α := max_le_max (le_max_right ..) le_rfl
  unfold early
  split
  · exact g
  exact max_le g (m.trans v)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
