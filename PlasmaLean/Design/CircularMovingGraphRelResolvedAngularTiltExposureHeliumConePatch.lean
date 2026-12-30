/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConeIso
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConeRead

/-! # Directional patches for the helium source -/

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

/-- At a live point with small stress, every direction sufficiently aligned
with the current has the low-band birth signal. The exceptional set is common. -/
def Cone (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d) (κ δ : ℝ) : Prop :=
  ∀ᵐ z : Space, Live d r z →
    let Y := J.state w Λ (S (w/Λ))
    (∀ v : Space, |⟪Y.stress z v,v⟫| ≤ δ * Y.pressure z * ‖v‖^2) →
    ∀ e : Space, ‖e‖ = 1 → κ*‖Y.current z‖ ≤ ⟪Y.current z,e⟫ →
      Sign (fun q => source d 0 (z,4,q)) e

theorem Cone.patch {κ : ℝ} {r : Measurement d} (h : Cone d r κ δ) {A U : Set Space}
    (o : IsOpen U) (n : U.Nonempty) (j : U ⊆ A) {E : Space} (e : ‖E‖ = 1)
    (live : ∀ᵐ z ∂volume.restrict U, Live d r z ∧
      let Y := J.state w Λ (S (w/Λ))
      (∀ v : Space, |⟪Y.stress z v,v⟫| ≤ δ * Y.pressure z * ‖v‖^2) ∧
        κ*‖Y.current z‖ ≤ |⟪Y.current z,E⟫|) :
    SignOn d A E := by
  refine ⟨U,o,n,j,?_⟩
  filter_upwards [live,ae_restrict_of_ae h] with z b a
  have g := a b.1 b.2.1
  rcases le_abs.mp b.2.2 with u|u
  · exact Or.inl (g E e u)
  right
  apply g (-E) (by rw [norm_neg,e])
  rwa [inner_neg_right]

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
