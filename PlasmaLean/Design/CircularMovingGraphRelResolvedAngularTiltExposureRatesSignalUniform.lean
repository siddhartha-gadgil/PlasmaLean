/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalMenu
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesLimit

/-! # Finitely many exposure grids detect the tritium obstruction at every product rate -/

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

/-- The menu and tolerance precede the rates. From this finite list one
grid works simultaneously for all solutions, windows and directions. -/
theorem uniform_test (d₀ : BalancedPulse b W S w Λ L F hi rate) (q : 0 < δ)
    (R : ℝ) (M₀ : ℕ) :
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ Y ≥ (1:ℝ), ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R → Y ≤ α 1 →
      ∃ m ∈ Icc (max 1 M₀) N, Test d₀ δ α m η := by
  let P : (Fin 6 → ℝ) → Prop := fun z => (∀ i, 0 ≤ z i) ∧ z 0 ≤ R ∧ z 2 ≤ R
  suffices h : ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ Y ≥ (1:ℝ), ∀ z, P z → Y ≤ z 1 →
      ∃ m ∈ Icc (max 1 M₀) N, Test d₀ δ z m η by
    obtain ⟨N,η,e,Y,f,g⟩ := h
    exact ⟨N,η,e,Y,f,fun z p l r => g z ⟨p,l,r⟩⟩
  refine finite_grids P (fun z => z 1) (Test d₀ δ) (fun h => h.smaller) ?_ M₀
  intro z p t
  obtain ⟨a,φ,i,k⟩ := subsequence d₀ R z (fun n => (p n).1)
    (fun n => (p n).2.1) (fun n => (p n).2.2) t
  exact ⟨φ,i,a.test d₀ q R (αₙ:=fun n => z (φ n)) (fun n => (p (φ n)).1)
    (fun n => (p (φ n)).2.1) (fun n => (p (φ n)).2.2) (t.comp i.tendsto_atTop) k⟩

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
