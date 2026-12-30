/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedSampling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumJoin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdUpper

/-! # Warm detectors share the upper bound for every fitted coefficient -/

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

theorem projected_duration (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (q : 0 < δ) (R : ℝ) (U : Set Space) (k : ∀ e : Space, ‖e‖ = 1 → ¬ Tendsto (fun n : ℕ =>
      Real.exp (-freq 1950 * n) • Sensor.probe U e (packetWave d₀ (-(n:ℝ)))) atTop (𝓝 0)) :
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ y : BalancedPulse b W S w Λ L F hi (Mixed.clock ξ), ∀ r : Measurement y,
    ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D → U ⊆ D → D ⊆ expand Λ v.W →
    ∀ E : Space, ‖E‖ = 1 → ∀ H T : ℝ, T ≤ 10 →
      Tritium.Fits (Sensor.measuredJoules y D E r) H η T → T ≤ B/pairClock ξ := by
  obtain ⟨N,e,t,c,g,Y,i,f⟩ := projected_sampling d₀ R U k
  obtain ⟨B,o,v₀⟩ := Rates.uniform_duration d₀ q R
  refine ⟨max (B/c) (10*Y),lt_max_of_lt_left (div_pos o g.1),?_⟩
  filter_upwards [v₀,Ioo_mem_nhdsGT t.1] with η h a
  refine ⟨h.1,?_⟩

  intro ξ p l j y r D m w u z E n H T b fit
  apply join g i o b ((h.2 ξ p l j y r H T b).2 D m w z E n fit)
  intro v₁ y₁
  exact ((f ξ p l j v₁ y₁ y r D m u z E n).smaller a.1 a.2.le).duration
    (lt_of_lt_of_le (by norm_num) (i.trans y₁)) fit

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
