/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetQuartic
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureFieldCap
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasurement

/-! # Uniform L² cap for the Maxwell source from the phase-space support -/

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


theorem compact_cap (Y : MaxwellGroup.State) {R C : ℝ}
    (h : ∀ᵐ z ∂volume, ‖Y z‖ ≤ C ∧ (z ∉ closedBall (0:Space) R → Y z = 0)) :
    ‖Y‖ ≤ Real.sqrt (volume.real (closedBall (0:Space) R) * C^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s:=closedBall (0:Space) R)
    (h.mono (fun z u v => by simp [u.2 v]))]
  have m : IntegrableOn (fun _ : Space => C^2) (closedBall (0:Space) R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have j : ∀ᵐ z ∂volume.restrict (closedBall (0:Space) R), ‖Y z‖^2 ≤ C^2 :=
    (ae_restrict_of_ae h).mono (fun _ u => pow_le_pow_left₀ (norm_nonneg _) u.1 2)
  have i : IntegrableOn (fun z => ‖Y z‖^2) (closedBall (0:Space) R) := by
    refine m.mono' ((Lp.aestronglyMeasurable Y).norm.pow 2).restrict ?_
    filter_upwards [j] with z u
    exact (Real.norm_of_nonneg (sq_nonneg _)).trans_le u
  refine (integral_mono_ae i m j).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

def currentBound (b : Family J x (chargeUnit ε) M 10) (Λ L : ℝ) :=
  Real.sqrt (volume.real (closedBall (0:Space) (Λ*b.R+10)) *
    (cellCap (b.P.A+10*b.N) L * ‖charges (chargeUnit ε)‖)^2)

theorem current_bound (r : Measurement d) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), ‖-d.evolution.J s‖ ≤ currentBound b Λ L := by
  filter_upwards [source_cap d.profile d.evolution r.traces] with s h
  exact compact_cap _ h

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
