/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestJoules
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureLimit

/-! # A uniform five-time obstruction for actual electric energies -/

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

/-- Fix a late enough exposure spacing. For all sufficiently high tritium
rates, no pure quartic fits the five observed energies. The coefficient may
even be chosen after observing the pulse. The same five times work for all
measured solutions, all detector windows covering the rim and all directions. -/
theorem five_times (d₀ : BalancedPulse b W S w Λ L F hi rate) (q : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ ∃ η ∈ Ioo (0:ℝ) 1,
    ∀ᶠ y : ℝ in atTop, 0 < y ∧ 5*t/y ≤ 1 ∧
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), ∀ r : Measurement d,
        Obstruction d r δ t y η := by
  filter_upwards [robust d₀ (Sensor.permittivity d₀) q,eventually_ge_atTop 1] with t m v
  obtain ⟨η,e,ρ,j,b₀⟩ := m
  have a := zero_lt_one.trans_le v
  have k := Five.eventually a fun s p => electric d₀ p (j s)
  refine ⟨v,η,e,?_⟩
  filter_upwards [k,eventually_gt_atTop 0,eventually_ge_atTop (5*t)] with y l z u
  have w := (div_le_one z).mpr u
  refine ⟨z,w,?_⟩
  intro d r
  obtain ⟨i,g⟩ := b₀ (fun s => normalizedElectric d (s/y)) (fun s h => l s h d r)
  exact obstruction v z (w.trans (by norm_num)) r i g

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
