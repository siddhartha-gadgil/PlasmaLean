/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumVaries
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumSampling

/-! # A finite test on the actual pulse when newborn helium scatters fastest -/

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

theorem finite_test (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (r₀ : Measurement d₀) (p : 0 < ε) (j : Overlap d₀ r₀) (R : ℝ) :
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (2:ℝ),
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R → α 1 ≤ c*α 4 → Y ≤ α 4 →
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock α), Measurement d →
        MissSample (electricJoules d) N (α 4) η := by
  apply sampling d₀ R
  intro α n l r u t h
  obtain ⟨a,k,V,φ,i,g⟩ := extract d₀ R α n l r u t h
  exact ⟨φ,fun s => prompt a d₀ s + V,i,g,nonconstant d₀ r₀ p j a k V⟩

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
