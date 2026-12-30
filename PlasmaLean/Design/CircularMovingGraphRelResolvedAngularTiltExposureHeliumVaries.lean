/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAnalyticExtract
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumGrowth

/-! # A finite-exposure obstruction for every additive dipole field -/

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

/-- If the norm squared were constant at these exposures, analytic
continuation would force decay on the negative axis, contrary to the
signed birth current on the activated patch. -/
theorem nonconstant (d : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement d) (p : 0 < ε) (j : Overlap d r) (a : Rates) (k : a.k 4 = 1)
    (V : MaxwellGroup.State) :
    ¬ ∃ D : ℝ, ∀ m : ℕ, ‖prompt a d (1+1/((m:ℝ)+1)) + V‖^2 = D := by
  rintro ⟨D,f⟩
  let Z := a.restSlow (chargeUnit ε) L (source d 0)
  let P := read (chargeUnit ε) L (pick time) (source d 0)
  let W := read (chargeUnit ε) L (pick square) (source d 0)
  apply growth d r p j
  refine flat_reciprocal (packet_analytic d) (Z+V) P W D ?_ (freq_pos _)
  intro m
  let t := 1+1/((m:ℝ)+1)
  have i : 0 < t := by unfold t; positivity
  have w := formula a d k i
  change (t^2/2) • prompt a d t = (t^2/2) • Z + t • P - W + packetWave d t at w
  have eq : (t^2/2) • (Z + V) + t • P - W + packetWave d t =
      (t^2/2) • (prompt a d t + V) := by
    rw [smul_add,smul_add,w]
    abel
  dsimp only
  rw [eq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,show ‖prompt a d t+V‖^2 = D from f m]
  ring

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
