/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearSource

/-! # Linear growth of the field increment at arbitrary scattering strengths -/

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


theorem forced_bound {P : ℝ} (h : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), ‖I s‖ ≤ P)
    (ht : t ∈ Icc (0:ℝ) 10) :
    ‖forced 0 I t‖ ≤ P*t := by
  rw [forced,(free t).norm_map,interaction,zero_add]
  have a : ∀ᵐ s ∂volume, s ∈ Ι (0:ℝ) t → ‖free (-s) (I s)‖ ≤ P := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with s q
    rw [uIoc_of_le ht.1,(free (-s)).norm_map]
    exact fun hs => q (Ioc_subset_Ioc_right ht.2 hs)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const_ae a).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht.1])

/-- A ten-second all-space L² estimate independent of all six rates.
The current at time zero holds the initial self-field exactly fixed. -/
theorem field_linear (r : Measurement d) (ht : t ∈ Icc (0:ℝ) 10) :
    let U := field v d.width d.length
    ‖forced U (fun s => -d.evolution.J s) t - U‖ ≤ linearBound b w Λ L * t := by
  have i := d.evolution.whole.timeInt
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    i.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d ht.1,sub_self] at a
  dsimp only
  rw [a]
  exact forced_bound (gap_bound r) ht

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
