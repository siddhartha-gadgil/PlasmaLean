/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumWeak

/-! # The inverse dipole test for a fast species -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

variable (P : Relaxation.Window) (i : Fin 6) (E : Space)

/-- An inverse for the dipole part of the singular angular operator.
The low-momentum gate is placed before inversion. -/
def inverse (p : Space) := (-(‖p‖^3)/2) * P.component 0 (masses i) E p

theorem inverse_compact : HasCompactSupport (inverse P i E) :=
  (P.component_compact 0 _ _).mul_left

theorem inverse_smooth : ContDiff ℝ ∞ (inverse P i E) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p = 0
  · subst p
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:Space) P.pa] with y hy
    rw [inverse,Relaxation.Window.component,Relaxation.Window.weight,
      P.small (mem_ball_zero_iff.mp hy).le,zero_mul,zero_mul,mul_zero]
  have d : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) p := contDiffAt_id.norm ℝ h
  exact (((d.pow 3).neg).div_const 2).mul (P.component_smooth 0 (masses_pos i) E).contDiffAt

open Bath Column.Change in
theorem inverse_image : Image (inverse P i E) (P.component 0 (masses i) E) := by
  intro p
  have d : AngleTest.lap (inverse P i E) p =
      AngleTest.lap (fun u => (-(‖p‖^3)/2) * P.component 0 (masses i) E u) p := by
    have v (j : Fin 3) : AngleTest.curve (inverse P i E) j p =
        AngleTest.curve (fun u => (-(‖p‖^3)/2) * P.component 0 (masses i) E u) j p := by
      funext s
      simp only [AngleTest.curve,Function.comp_def,inverse]
      rw [show ‖AngleTest.orbit j p s‖ = ‖p‖ from (axisRotation j s).norm_map _]
    simp only [AngleTest.lap,v]
  rw [d,lap_const,P.lap]
  by_cases h : p = 0
  · subst p
    rw [Relaxation.Window.component,Relaxation.Window.weight,
      P.small (by rw [norm_zero]; exact P.pa.le)]
    ring
  have n := norm_ne_zero_iff.mpr h
  field_simp

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
