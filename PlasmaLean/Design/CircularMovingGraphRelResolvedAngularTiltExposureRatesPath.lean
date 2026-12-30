/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesOperators

/-! # Convergence of rate ratios along sequences -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

/-- The tritium parameter grows without bound. The three other rates
that need not be bounded are compactified individually. -/
structure Path (R : ℝ) (α : ℕ → Fin 6 → ℝ) : Prop where
  pos : ∀ n i, 0 ≤ α n i
  left : ∀ n, α n 0 ≤ R
  right : ∀ n, α n 2 ≤ R
  high : Tendsto (fun n => α n 1) atTop atTop
  finite : ∀ i ∉ a.lost, Tendsto (fun n => α n i / α n 1) atTop (𝓝 (a.k i))
  diverge : ∀ i ∈ a.lost, Tendsto (fun n => α n i / α n 1) atTop atTop

variable {a} {α : ℕ → Fin 6 → ℝ}

theorem Path.band (h : a.Path R α) (n : ℕ) :
    Mixed.Band R (fun _ => ‖α n‖) (α n 1) (α n) :=
  ⟨h.pos n,rfl,h.left n,h.right n,fun i _ => (le_abs_self _).trans (norm_le_pi_norm (α n) i)⟩

def slopeAt (a : Rates) (d₀ : BalancedPulse b W S w Λ L F hi rate) (s : ℝ) :=
  correction (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d₀) s

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
