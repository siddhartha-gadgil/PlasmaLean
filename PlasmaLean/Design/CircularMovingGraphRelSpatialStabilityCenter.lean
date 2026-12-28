/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVelocity

/-! # Uniform lower bounds after subtracting the measured grid velocity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Contract Cuts Rel.Transfer
variable {a : Rel.Kernel.Preparation} {c n t : ℝ} {x : Rel.Kernel.Zone a c n}
    {P : Parameters} {u : ℝ → Space → Cell}
    {W : Set Space} {σ : SI.System W} {z : Space}

open SI.System

/-- The same scalar test works at arbitrary prescribed mean velocities.
The reference integral gains a nonnegative shift by isotropy. -/
theorem centered_integral (i : Fin 4) (m : Space) (μ : Measure Space) [IsFiniteMeasure μ] :
    (∫ p, ‖velocity i p-m‖^2 ∂μ) = (∫ p, ‖velocity i p‖^2 ∂μ) -
      2*⟪m,∫ p, velocity i p ∂μ⟫ + μ.real univ * ‖m‖^2 := by
  have a : Integrable (fun p => ‖velocity i p‖^2) μ := by
    apply Integrable.of_bound ((velocity_cont i).norm.pow 2).aestronglyMeasurable (maxSpeed^2)
    exact ae_of_all _ fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (speed i _) _)
  have b := ((velocity_int (μ:=μ) i).const_inner m).const_mul (2:ℝ)
  have e (p) : ‖velocity i p-m‖^2 = ‖velocity i p‖^2 - 2*⟪m,velocity i p⟫+‖m‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  simp_rw [e]
  erw [integral_add (a.sub b) (integrable_const _),integral_sub a b,integral_const_mul,
    integral_inner (velocity_int i),integral_const,smul_eq_mul]

theorem centered_value (th : Spatial.Thermal σ a.p P u) (i : Fin 4) (m : Space)
    (t : ℝ) (z : Space) :
    σ.meter.raw i t z - 2*⟪m,σ.meter.j i t z⟫ + σ.meter.ρ i t z * ‖m‖^2 =
      ∫ p, ‖velocity i p-m‖^2 ∂SI.phase (σ.u i) t z := by
  have := physical_finite th i t z
  rw [centered_integral,raw_eq,j_eq,← SI.phase_number]
  rfl

theorem centered_lower (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : Fin 4) (z m : Space) (b : ‖m‖ ≤ maxSpeed) :
    10^20*n*(Fusion.keV*SI.vel x t i) -
      10^20*(2*maxSpeed)^2*‖Operation.restore u t z - (inventory x).cell t‖ ≤
    σ.meter.raw i t z - 2*⟪m,σ.meter.j i t z⟫ + σ.meter.ρ i t z * ‖m‖^2 := by
  have h (p : Space) : |‖velocity i p-m‖^2| ≤ (2*maxSpeed)^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le ..).trans ((add_le_add (speed i p) b).trans_eq (two_mul _).symm)) _
  have k := weight_error (φ:=fun p => ‖velocity i p-m‖^2) th ht x i
    (((velocity_cont i).sub continuous_const).norm.pow 2).measurable h z
  have := population_finite x ht i
  have e : (∫ p, velocity i p ∂SI.population x ht i) = 0 := by
    unfold velocity
    rw [integral_smul,SI.pop_flux,smul_zero]
  have y : (∫ p, ‖velocity i p‖^2 ∂SI.population x ht i) = Fusion.keV*SI.vel x t i := by
    simp_rw [velocity_energy,integral_const_mul,SI.pop_vel]
  rw [centered_integral i m (SI.population x ht i),e,y,inner_zero_right] at k
  rw [centered_value th]
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^20)
    (show 0 ≤ n by linarith [x.density.1]))
    (mul_nonneg (measureReal_nonneg (μ:=SI.population x ht i) (s:=univ)) (sq_nonneg ‖m‖))
  linarith only [p,(abs_le.mp k).1]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
