/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesMaxwellKernel

/-! # Only dipole-bearing rates enter the free-propagated background error -/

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

namespace Rates

variable {a : Rates} {α : ℕ → Fin 6 → ℝ} {R η y : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

/-- The raw dipole source reads exactly the deuterium and electron rates. The artificial
truncation here applies only to this term in the estimate. -/
theorem dipole_near (h : a.Path R α) (p : 0 < s) (e : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc (0:ℝ) (s/(α n 1)),
      ‖free (s/α n 1-t) ((α n 1*t) • pulseSlope d₀.profile.data (α n) t) -
        (α n 1*t) • pulseSlope d₀.profile.data (α n) 0‖ ≤ η := by
  filter_upwards [h.high.eventually (Mixed.bounded_near d₀ R (fun _ => R) p e)]
    with n j
  let f : Fin 6 → ℝ := fun i => if i = 0 ∨ i = 1 ∨ i = 2 then α n i else 0
  have l : Mixed.Band R (fun _ => R) (α n 1) f := by
    refine ⟨?_,rfl,h.left n,h.right n,?_⟩
    · intro i
      unfold f
      split
      · exact h.pos n i
      exact le_rfl
    intro i u
    unfold f
    split
    next b =>
      rcases b with rfl|rfl|rfl
      · exact h.left n
      · exact (u rfl).elim
      exact h.right n
    exact (h.pos n 0).trans (h.left n)
  exact j f l

end Rates

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
