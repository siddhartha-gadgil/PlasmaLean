/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationLower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltClockAll

/-! # Visibility of every polarization on one fixed launch -/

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

open Sensor

theorem probe_mono {D' : Set Space} (j : D ⊆ D') (e : Space) (B : MaxwellGroup.State) :
    ‖Sensor.probe D e B‖ ≤ ‖Sensor.probe D' e B‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top ?_
  rw [eLpNorm_congr_ae (probe_ae D e B),eLpNorm_congr_ae (probe_ae D' e B)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ j)

theorem probe_cap (D : Set Space) {e : Space} (a : ‖e‖ = 1) :
    ‖Sensor.probe D e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  have m := probe_gap D e a (project_idempotent A) (map_zero project)
  rw [probe_project,map_zero,norm_zero,sub_zero,abs_norm,sub_zero] at m
  rw [one_mul]
  exact m.trans (contraction electric_projection A)

theorem probe_perp {e : Space} :
    Sensor.probe D e (current₀ d) = 0 ↔ Perpendicular d D e := by
  have g : ∀ᵐ z ∂volume.restrict D,
      Sensor.probe D e (current₀ d) z = ⟪e,(J.state w Λ (S (w/Λ))).current z⟫ := by
    filter_upwards [probe_ae D e (current₀ d),ae_restrict_of_ae (current_value d)]
      with z u v
    rw [u,v,read_source]
  constructor
  · intro h
    filter_upwards [g,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z u v
    rw [← u,h,v,Pi.zero_apply]
  intro h
  apply Lp.ext
  filter_upwards [g,h,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z u t v
  exact (u.trans t).trans v.symm

variable {m : ℝ → ℝ} {C : ℝ}

theorem all_visible (h : Polarized d m C) (v₀ : 0 < δ)
    (u : rim v w Λ δ ⊆ D) {e : Space} (a : ‖e‖ = 1) :
    Visible (current₀ d) (Sensor.probe D e) := by
  apply visible_probe
  intro f
  have b := probe_mono u e (current₀ d)
  rw [f,norm_zero,norm_le_zero_iff] at b
  have b' := probe_perp.mp b
  have k := h.growth δ v₀ e a 1 0
  rw [Sensor.factor,ite_eq_left b'] at k
  norm_num at k

theorem norm_floor (D : Set Space) (V : MaxwellGroup.State)
    (k : ∀ e : Space, ‖e‖ = 1 → Sensor.probe D e V ≠ 0) :
    ∃ m > (0:ℝ), ∀ e : Space, ‖e‖ = 1 → m ≤ ‖Sensor.probe D e V‖ := by
  have c : Continuous (fun e => ‖Sensor.probe D e V‖) :=
    ((probeFamily D).continuous.clm_apply (continuous_const (y:=V))).norm
  have g : (sphere (0:Space) 1).Nonempty :=
    ⟨Layer.axis 0,mem_sphere_zero_iff_norm.mpr (Layer.unit_axis _)⟩
  obtain ⟨x,u,j⟩ := (isCompact_sphere _ _).exists_isMinOn g c.continuousOn
  exact ⟨_,norm_pos_iff.mpr (k x (mem_sphere_zero_iff_norm.mp u)),
    fun _ n => j (mem_sphere_zero_iff_norm.mpr n)⟩

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
