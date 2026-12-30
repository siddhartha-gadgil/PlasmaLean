/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedCurrent

/-! # Finite and diverging angular rates relative to tritium -/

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


/-- Rates divided by the tritium rate in the limit. The set `lost`
records ratios diverging to infinity. Their finite coefficient is put
at zero, and their leading trial is required to be radial. -/
structure Rates where
  k : Fin 6 → ℝ
  lost : Set (Fin 6)
  pos : ∀ i, 0 ≤ k i
  zero : ∀ i ∈ lost, k i = 0
  keep : ∀ i : Fin 6, i < 3 → i ∉ lost
  d : k 0 = 0
  t : k 1 = 1
  e : k 2 = 0

def Packets (G : Species.Phase → ℝ) : Prop :=
  ∀ P : (Species.Phase → ℝ) → Prop, P 0 →
    (∀ A B, P A → P B → P (A+B)) →
    (∀ A : Species.Phase → ℝ, Radial (fun _ => A) → ∀ b n, P (packet (fun _ => A) b n 0)) → P G

def generator (k : Fin 6 → ℝ) (F : Species.Phase → ℝ) (z : Species.Phase) :=
  k z.2.1 / ‖z.2.2‖^3 * Bath.AngleTest.lap (fun p => F (z.1,z.2.1,p)) z.2.2

namespace Rates

variable (a : Rates)

def rhs (X Y : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  deriv (fun t => X t z) s - generator a.k (X s) z - generator 1 (Y s) z

structure Pair (X Y : ℝ → Species.Phase → ℝ) : Prop where
  lead : Trial X
  aux : Profile Y
  radial : ∀ i ∈ a.lost, ∀ s x p p', ‖p‖ = ‖p'‖ → X s (x,i,p) = X s (x,i,p')
  off : ∀ i ∉ a.lost, ∀ s x p, Y s (x,i,p) = 0

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
