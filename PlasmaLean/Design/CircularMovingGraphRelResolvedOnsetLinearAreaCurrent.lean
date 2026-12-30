/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearAreaCap

/-! # Area scaling of the exact current at every represented time -/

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


def areaLoad (b : Family J x (chargeUnit ε) M 10) (L C : ℝ) :=
  cellCap (b.P.A+10*b.N) L * ‖charges (chargeUnit ε)‖^2 * C

variable {r : Measurement d}

theorem area_current (m : Measured r y K C₀) (ht : t ∈ Icc (0:ℝ) 10)
    (j : ∀ᵐ a ∂volume, V a = cellFlow masses (charges (chargeUnit ε)) (r.cells t a)) :
    ‖V‖^2 ≤ areaLoad b L C₀ * (w+13) * Λ^2 := by
  have p (a : Space) := cellCap_le (r.traces.box t a) (r.traces.support t a)
  let P := cellCap (b.P.A+10*b.N) L * ‖charges (chargeUnit ε)‖^2
  have np : 0 ≤ P := mul_nonneg ((norm_nonneg _).trans (p 0)) (sq_nonneg _)
  obtain ⟨i,h⟩ := m.bulk t ht
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner (𝕜:=ℝ) V V) (i.const_mul P) ?_).trans ?_
  · filter_upwards [j] with a u
    rw [real_inner_self_eq_norm_sq,u]
    exact square_cap _ _ _ (sharp_zero _ x y Λ t a) (p a)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h np).trans_eq ?_
  unfold P areaLoad
  ring

theorem area_launch (m : Measured r y K C₀) :
    ‖current₀ d‖^2 ≤ areaLoad b L C₀ * (w+13) * Λ^2 := by
  apply area_current m (t:=0) (by constructor <;> norm_num)
  filter_upwards [carries d,Species.current_eq masses (charges (chargeUnit ε))
    masses_pos d.profile.data.total,Measure.ae_ae_of_ae_prod d.profile.data.law] with a h u ha
  rw [h,u,cellFlow]
  apply integral_congr_ae
  filter_upwards [ha,m.preserved.launch.2.2.2 a] with p i k
  rw [i,k]

theorem area_source (m : Measured r y K C₀) :
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
      ‖d.evolution.J s‖^2 ≤ areaLoad b L C₀ * (w+13) * Λ^2 := by
  filter_upwards [r.traces.slices,d.evolution.whole.current,ae_restrict_mem measurableSet_Ioc]
    with s j h hs
  apply area_current m (Ioc_subset_Icc_self hs)
  filter_upwards [j,h] with a u v
  rw [u]
  exact v

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
