/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesMaxwell

/-! # Free propagation of the dipole term at an arbitrary diverging clock -/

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

namespace Observe

variable {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ} {R η : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

/-- The raw dipole source reads exactly the deuterium and electron rates. The artificial
truncation here applies only to this term in the estimate. -/
theorem dipole_near (g : ∀ n i, 0 ≤ α n i)
    (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R) (u : Tendsto y atTop atTop) (p : 0 < s) (e : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc (0:ℝ) (s/(y n)),
      ‖free (s/y n-t) ((y n*t) • pulseSlope d₀.profile.data (α n) t) -
        (y n*t) • pulseSlope d₀.profile.data (α n) 0‖ ≤ η := by
  filter_upwards [u.eventually (Mixed.bounded_near d₀ R (fun _ => R) p e),u.eventually (eventually_ge_atTop (0:ℝ))]
    with n j m
  let f : Fin 6 → ℝ := fun i => if i = 0 ∨ i = 2 then α n i else if i = 1 then y n else 0
  have t : Mixed.Band R (fun _ => R) (y n) f := by
    refine ⟨?_,rfl,l n,r n,?_⟩
    · intro i
      unfold f
      split
      · exact g n i
      split
      · exact m
      exact le_rfl
    intro i u
    unfold f
    split
    next b =>
      rcases b with rfl|rfl
      · exact l n
      exact r n
    exact (g n 0).trans (l n)
  exact j f t

end Observe

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
