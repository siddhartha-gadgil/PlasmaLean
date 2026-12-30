/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConePatch
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAxisDirection

/-! # The actual helium source in a uniform cone of directions -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem Tolerance.directional {κ : ℝ} (tol : Tolerance x κ δ)
    (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d)
    (p : 0 < ε) (k : κ ∈ Ioc (0:ℝ) 1) :
    Cone d r κ δ := by
  unfold Cone
  filter_upwards [Every.launch_eq r.traces,law d] with z e h a
  intro Y stress E unit proj
  have t : 0 < b.P.q := by rw [b.compatible.2.2.2.1]; norm_num
  have f := launch_fuel d.profile.data (charge_pos p) a.scale.1.le a.current
  have sc : Y.scale z ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num : (0:ℝ) < 0.99) a.scale.1,a.scale.2⟩
  have g := f.direction t (h.1 0 (Or.inl rfl)) (h.1 1 (Or.inr rfl))
    a.current k unit proj (tol _ sc _ _ stress (chargeUnit ε) (Y.current z))
  have u := a.gate
  rw [e] at u
  exact g.shift u h.2

/-- The stress tolerance precedes the choice of size, launch, angular
rates, representative, and observation direction. -/
theorem directional (x : Zone v.a c 1) (κ : ℝ) (k : κ ∈ Ioc (0:ℝ) 1) :
    ∃ δ > (0:ℝ), ∀ {ε M w Λ L F : ℝ} {u : Traces v} {J : Gaps u}
      {S : ℝ → Ray.MatrixField} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
      {rate : Fin 6 → ℝ → ℝ} {b : Family J x (chargeUnit ε) M 10}
      (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d),
      0 < ε → Cone d r κ δ := by
  obtain ⟨δ,p,h⟩ := tolerance x κ k
  refine ⟨δ,p,?_⟩
  intro ε M w Λ L F u J S W hi rate b d r a
  exact h.directional d r a k

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
