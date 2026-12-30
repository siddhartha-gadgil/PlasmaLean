/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureData

/-! # A five-point filter for quartic coefficients -/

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

def Five (t s : ℝ) : Prop :=
  s = t ∨ s = 2*t ∨ s = 3*t ∨ s = 4*t ∨ s = 5*t

theorem Five.mem (h : Five t s) (p : 1 ≤ t) : s ∈ Icc t (5*t) := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith

namespace Quartic

def value (a b c d e s : ℝ) := a + s*b + s^2*c + s^3*d + s^4*e

theorem extract (a b c d e t : ℝ) :
    let f := value a b c d e
    a = 5*f t - 10*f (2*t) + 10*f (3*t) - 5*f (4*t) + f (5*t) ∧
    24*(t^2*c) = 71*f t - 236*f (2*t) + 294*f (3*t) - 164*f (4*t) + 35*f (5*t) := by
  dsimp only [value]
  constructor <;> ring

theorem small {a b c d e t η : ℝ}
    (h : ∀ s, Five t s → |value a b c d e s| < η) :
    a < 40*η ∧ t^2*c < 40*η := by
  have a₁ := abs_lt.mp (h _ (.inl rfl))
  have a₂ := abs_lt.mp (h _ (.inr (.inl rfl)))
  have a₃ := abs_lt.mp (h _ (.inr (.inr (.inl rfl))))
  have a₄ := abs_lt.mp (h _ (.inr (.inr (.inr (.inl rfl)))))
  have a₅ := abs_lt.mp (h _ (.inr (.inr (.inr (.inr rfl)))))
  obtain ⟨v,w⟩ := extract a b c d e t
  constructor <;> linarith

end Quartic

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
