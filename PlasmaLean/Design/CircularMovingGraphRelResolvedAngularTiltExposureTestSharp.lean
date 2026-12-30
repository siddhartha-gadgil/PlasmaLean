/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestDuration
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTestPulse

/-! # The exact order of the simultaneous initial quartic interval -/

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

open Sensor

/-- At small fixed relative error, the common initial validity interval has
order 1/y. Even fitting a single record with an arbitrary new coefficient
cannot extend its interval beyond 5t/y. -/
theorem sharp {m : ℝ → ℝ} {C : ℝ} (h : Polarized d m C) (q : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop, 0 < y ∧ 5*t/y ≤ 1 ∧
      ∀ d' : BalancedPulse b W S w Λ L F hi (clock y), ∀ r : Measurement d',
        Tritium.CommonFit d r δ η (c/y) ∧ Obstruction d' r δ t y η := by
  filter_upwards [five_times d q] with t j
  obtain ⟨u,e,a,g⟩ := j
  refine ⟨u,?_⟩
  filter_upwards [Ioo_mem_nhdsGT a.1] with η b₀
  have x : η ∈ Ioo (0:ℝ) 1 := ⟨b₀.1,b₀.2.trans a.2⟩
  obtain ⟨c,k,l⟩ := Tritium.common_fit h q x (α:=fun _ => 0) (fun _ => le_rfl)
  refine ⟨x,c,k,?_⟩
  filter_upwards [g,l] with y s n
  exact ⟨s.1,s.2.1,fun d' r => ⟨n d' r,(s.2.2 d' r).smaller b₀.1 b₀.2.le⟩⟩

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
