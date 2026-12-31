/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitCoefficient
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRefitTerminal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveJoint

/-! # Continuous measured records at all angular rates -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

namespace Refit

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {Y₀ : ℝ → ℝ} {H₀ η U k z₀ ρ C : ℝ}
open Sensor

theorem regular (h : Readout d dc P Y₀ H₀) :
    ContinuousOn (fun t => Y₀ t / t^4) (Ioc (0:ℝ) 10) := by
  have u : ContinuousOn (velocity dc) (Ioc (0:ℝ) 10) := by
    have k : ContinuousOn (fun t : ℝ => t⁻¹) (Ioc (0:ℝ) 10) :=
      continuousOn_id.inv₀ (fun _ i => i.1.ne')
    exact k.smul (dc.evolution.whole.continuous.sub
      (continuous_const (y := field v dc.width dc.length))).continuousOn
  have c : ContinuousOn (fun t => energyRate ‖P (velocity dc t)‖) (Ioc (0:ℝ) 10) :=
    continuousOn_const.mul ((P.continuous.comp_continuousOn u).norm.pow 2)
  refine (c.div (continuousOn_id.pow 2) (fun _ i => (pow_pos i.1 2).ne')).congr ?_
  intro t i
  change Y₀ t / t^4 = energyRate ‖P (velocity dc t)‖ / t^2
  rw [← h.energy t i,div_div]
  ring

theorem record (h : Readout d dc P Y₀ H₀) (q : 0 < H₀)
    (f : Tendsto (fun t => Y₀ t/t^4) (𝓝[>] 0) (𝓝 H₀)) :
    Record Y₀ H₀ :=
  ⟨q,f,regular d h,fun _ i => nonnegative d h i⟩

theorem late (i : 0 < C) (a : 0 < η) (a' : η < 1) (j : 0 < k)
    (e : C*k^2 ≤ H₀) {N : ℝ} (m : ∀ t ∈ Icc (0:ℝ) 10, Y₀ t ≤ N*t^2) :
    last Y₀ H₀ η ≤ lateBound N (C/(1+η)) η / k := by
  have l : 0 < C/(1+η) := by positivity
  have q : 0 < lateBound N (C/(1+η)) η := by unfold lateBound; positivity
  refine last_le (div_nonneg q.le j.le) ?_
  intro t h G w g
  have u : C/(1+η)*k^2 ≤ G := by
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < 1+η)]
    linarith only [e,(abs_le.mp w).2]
  have b := duration_of_error l a' j u (le_refl _) (m t (Ioc_subset_Icc_self h)) h.1 g
  exact (b.trans (min_le_right ..)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) j.le)

end Refit
end Relaxation
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
