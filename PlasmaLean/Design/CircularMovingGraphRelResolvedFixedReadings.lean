/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedConservation
public import PlasmaLean.Design.CircularMovingGraphRelResolvedLines

/-! # Fix the measured magnetic field on every protected point -/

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

theorem total_continuous (v : Device τ β) (p : 0 < w) (l : 0 < Λ) :
    Continuous (LaunchStress.magnetic v w Λ) :=
  (physical_smooth v p l).continuous.add (v.field_continuous.comp
    (show Continuous (fun x : Space => Λ⁻¹ • x) by fun_prop))

theorem total_pointwise (bd : LaunchCap.Bounds v.v v.H C₀) (p : 0 < w) (l : 0 < Λ)
    (a : Space) : ‖LaunchStress.magnetic v w Λ a‖ ≤ ‖readB‖ * C₀ + C₀ := by
  have ae : ∀ᵐ x, ‖LaunchStress.magnetic v w Λ x‖ ≤ ‖readB‖ * C₀ + C₀ := by
    filter_upwards [initial_bound bd p l,field_ae v p l] with x k e
    have j := (readB.le_opNorm _).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))
    rw [e,RelBackground.read_magnetic] at j
    exact (norm_add_le _ _).trans (add_le_add j (bd.incident _))
  have c := isClosed_le (total_continuous v p l).norm
    (continuous_const (y := ‖readB‖ * C₀ + C₀))
  exact c.closure_subset_iff.mpr Subset.rfl ((Measure.dense_of_ae ae) a)

theorem frozen_reading (d : BalancedPulse b W S w Λ L F hi rate)
    (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ a, t = 0 ∨ a ∈ shield v W w Λ →
      forced (field v d.width d.length) (fun s => -d.evolution.J s) t a =
        MaxwellGroup.magnetic (Traces.physical v w Λ a) := by
  by_cases h : t = 0
  · subst t
    filter_upwards [field_ae v d.width d.length] with a e _
    rw [MaxwellGroup.initial,e]
  filter_upwards [d.field_quiet_ae cover g sg ht] with a k ha
  exact k (shield_out (ha.resolve_left h) (by linarith [ht.2]))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
