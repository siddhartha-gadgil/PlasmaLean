/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearCap

/-! # The total current discrepancy at a fixed matched launch -/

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


/-- This L² norm is fixed by the launch geometry and its two length scales. -/
def initialNorm (v : Device τ β) (w Λ : ℝ) :=
  (eLpNorm (injection ∘ fieldCurl (Traces.physical v w Λ)) 2 volume).toReal

theorem initial_norm (d : BalancedPulse b W S w Λ L F hi rate) :
    ‖current₀ d‖ = initialNorm v w Λ := by
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (current_mem d).coeFn_toLp)

def linearBound (b : Family J x (chargeUnit ε) M 10) (w Λ L : ℝ) :=
  currentBound b Λ L + initialNorm v w Λ

theorem linearBound_nonneg (b : Family J x (chargeUnit ε) M 10) (w Λ L : ℝ) :
    0 ≤ linearBound b w Λ L :=
  add_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

theorem gap_bound (r : Measurement d) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
      ‖-d.evolution.J s - -current₀ d‖ ≤ linearBound b w Λ L := by
  filter_upwards [current_bound r] with s n
  refine (norm_sub_le _ _).trans (add_le_add n ?_)
  rw [norm_neg,initial_norm]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
