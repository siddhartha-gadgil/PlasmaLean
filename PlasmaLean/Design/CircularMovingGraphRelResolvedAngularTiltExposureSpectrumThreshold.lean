/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCritical

/-! # The weakest rim polarization attains the common cutoff -/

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


structure Threshold (d₀ : BalancedPulse b W S w Λ L F hi rate) (δ E : ℝ) : Prop where
  pos : 0 < E
  total : E ≤ critical d₀ project
  windows : ∀ D : Set Space, rim v w Λ δ ⊆ D → ∀ e : Space, ‖e‖ = 1 →
    E ≤ critical d₀ (Sensor.probe D e)
  attained : ∃ e : Space, ‖e‖ = 1 ∧ E = critical d₀ (Sensor.probe (rim v w Λ δ) e)

theorem Threshold.unique {E' : ℝ} (k : Threshold d₀ δ E) (l : Threshold d₀ δ E') :
    E = E' := by
  obtain ⟨e,u,q⟩ := k.attained
  obtain ⟨e',u',q'⟩ := l.attained
  exact le_antisymm ((k.windows _ Subset.rfl e' u').trans q'.ge)
    ((l.windows _ Subset.rfl e u).trans q.ge)

theorem critical_mono {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {P' : MaxwellGroup.State →L[ℝ] H'} (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (u : ∀ A, ‖P A‖ ≤ ‖P' A‖) :
    critical d₀ P ≤ critical d₀ P' := by
  have k (i : Fin 6) : plateau d₀ P i ≤ plateau d₀ P' i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (u _) 2) unit_pos.le
  exact min_le_min (k 0) (k 2)

theorem threshold (h : Polarized d₀ m C) (o : 0 < δ) :
    ∃ E, Threshold d₀ δ E := by
  let W := rim v w Λ δ
  have p (i) : Continuous (fun e => plateau d₀ (Sensor.probe W e) i) :=
    continuous_const.mul ((((probeFamily W).continuous.clm_apply
      (continuous_const (y:=Relaxation.share d₀.profile.data i))).norm).pow 2)
  have n : (sphere (0:Space) 1).Nonempty :=
    ⟨Layer.axis 0,mem_sphere_zero_iff_norm.mpr (Layer.unit_axis _)⟩
  obtain ⟨e,i,y⟩ := (isCompact_sphere _ _).exists_isMinOn n ((p 0).min (p 2)).continuousOn
  have x := mem_sphere_zero_iff_norm.mp i
  have j := all_visible h o Subset.rfl x
  refine ⟨_,critical_pos j,critical_mono d₀ ?_,?_,e,x,rfl⟩
  · intro A
    rw [← probe_project]
    exact contraction (probe_cap _ x) _
  intro D s u z
  exact (y (mem_sphere_zero_iff_norm.mpr z)).trans (critical_mono d₀ (probe_mono s _))

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
