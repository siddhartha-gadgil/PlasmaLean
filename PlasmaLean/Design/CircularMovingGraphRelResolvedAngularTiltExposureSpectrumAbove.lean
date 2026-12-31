/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumBelow

/-! # Sharp failure of fast activation at and above the threshold -/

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
namespace Spectrum

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


/-- The polarization and pure active mode are chosen once, before the
exposure horizon. In particular equality at the cutoff is excluded. -/
theorem Threshold.obstruct (cut : Threshold d₀ δ E) (h : Polarized d₀ m C) (o : 0 < δ) :
    ∃ i : Fin 6, (i = 0 ∨ i = 2) ∧ ∃ e : Space, ‖e‖ = 1 ∧
    plateau d₀ (Sensor.probe (rim v w Λ δ) e) i = E ∧
    ∀ U > (0:ℝ), ∃ N ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    N ≤ intensity α → α i = intensity α →
    ∀ d : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3), ∀ x : Measurement d,
    ∀ t ∈ Ioc (0:ℝ) (U/intensity α),
      perSquare (measuredJoules d (rim v w Λ δ) e x) t < E := by
  obtain ⟨e,n,q⟩ := cut.attained
  obtain ⟨i,r,u⟩ := weaker d₀ (Sensor.probe (rim v w Λ δ) e)
  have l := u.trans q.symm
  refine ⟨i,r,e,n,l,?_⟩
  intro U p
  obtain ⟨N,k,f⟩ := suppress (all_visible h o Subset.rfl n) r p
  refine ⟨N,k,?_⟩
  intro α p v a d x t y
  exact (f α p v a d x
    (window_readout d₀ x (measurable_rim (d:=d) δ) (rim_inside d δ) n) t y).trans_eq l

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
