/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumTest
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumJoin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdUpper

/-! # Upper bound on the duration of a quartic fit to the total electric energy -/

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

theorem duration (d : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d)
    (p : 0 < ε) (j : Overlap d r₀) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock α), Measurement d' →
    ∀ H T : ℝ, T ≤ 10 → Tritium.Fits (electricJoules d') H η T → T ≤ B/pairClock α := by
  obtain ⟨N,e,y,c₀,g,Y,i,k⟩ := finite_test d r₀ p j R
  obtain ⟨B,o,v⟩ := Rates.uniform_duration d zero_lt_one R
  refine ⟨max (B/c₀) (10*Y),lt_max_of_lt_left (div_pos o g.1),?_⟩
  filter_upwards [v,Ioo_mem_nhdsGT y.1] with η h a
  refine ⟨h.1,?_⟩
  intro α n l r d' w H T u b
  apply join g i o u ((h.2 α n l r d' w H T u).1 b)
  intro w₀ y₀
  exact ((k α n l r w₀ y₀ d' w).smaller a.1 a.2.le).duration
    (lt_of_lt_of_le (by norm_num) (i.trans y₀)) b

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
