/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalUniform

/-! # Sharp duration bounds on the tritium scale -/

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

/-- The obstruction excludes every quartic coefficient at each
detector. Accuracy up to the matching scale follows if the other
rates are at most a fixed multiple of the tritium rate. -/
theorem sharp {m : ℝ → ℝ} {C : ℝ} (h : Sensor.Polarized d m C)
    (q : 0 < δ) (R : ℝ) (M₀ : ℕ) :
    ∃ N : ℕ, ∃ Y ≥ (1:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∀ B : ℝ, ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R → Y ≤ α 1 →
      ∃ n ∈ Icc (max 1 M₀) N, 5*(n:ℝ)/α 1 ≤ 1 ∧
      ∀ d' : BalancedPulse b W S w Λ L F hi (Mixed.clock α), ∀ r : Measurement d',
        Obstruction d' r δ n (α 1) η ∧
        (Angular.six α ≤ B * α 1 → Tritium.CommonFit d r δ η (c/α 1)) := by
  obtain ⟨N,η,e,Y,l,t⟩ := uniform_test d q R M₀
  refine ⟨N,Y,l,?_⟩
  filter_upwards [Ioo_mem_nhdsGT e.1] with ρ j
  have k : ρ ∈ Ioo (0:ℝ) 1 := ⟨j.1,j.2.trans e.2⟩
  refine ⟨k,?_⟩
  intro B
  obtain ⟨c,a,b₀⟩ := Mixed.guaranteed h q k B
  refine ⟨c,a,?_⟩
  intro α p i r y
  obtain ⟨n,u,v,g⟩ := t α p i r y
  exact ⟨n,u,v,fun d' s => ⟨(g d' s).smaller j.1 j.2.le,
    fun z => b₀ α p (l.trans y) z d' s⟩⟩

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
