/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedNonflat

/-! # Taking a limit of approximate quartic fits on moving windows -/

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

namespace Sampling

theorem flat {A : ℕ → ℕ → MaxwellGroup.State} {G : ℝ → MaxwellGroup.State}
    {η : ℕ → ℝ} (h : Tendsto η atTop (𝓝 0))
    (v : ∀ m, Tendsto (fun n => A n m) atTop (𝓝 (G (sampleTime m))))
    {D : ℕ → Set Space} {U : Set Space} {e : ℕ → Space}
    (p : ∀ n, ‖e n‖ = 1) (j : ∀ n, U ⊆ D n)
    (a : ∀ m k, ∀ᶠ n in atTop,
      (1-η n)*‖Sensor.probe (D n) (e n) (A n m)‖^2 ≤
      (1+η n)*‖Sensor.probe (D n) (e n) (A n k)‖^2) :
    ∃ Q : Energy, (∃ E : Space, ‖E‖ = 1 ∧ ∀ X, ‖Sensor.probe U E X‖^2 ≤ Q X X) ∧
      ∃ c : ℝ, ∀ m, Q (G (sampleTime m)) (G (sampleTime m)) = c := by
  obtain ⟨Q,b⟩ := compact_form D e p
  have r (m k : ℕ) : Q (G (sampleTime m)) (G (sampleTime m)) ≤
      Q (G (sampleTime k)) (G (sampleTime k)) := by
    have u : Tendsto (fun _ : ℕ => (1:ℝ)) along (𝓝 1) := tendsto_const_nhds
    have o := h.mono_left along_le

    simpa only [sub_zero,add_zero,one_mul] using
      le_of_tendsto_of_tendsto ((u.sub o).mul (moving p b (v m)))
        ((u.add o).mul (moving p b (v k))) ((a m k).filter_mono along_le)
  exact ⟨Q,dominates p j b,_,fun m => le_antisymm (r m 0) (r 0 m)⟩

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
