/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityWeights

/-! # Directed velocity and raw second moment from the physical readings -/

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

def velocity (i : Fin 4) (p : Space) := SI.scale i • SI.speed i p

theorem speed (i : Fin 4) (p : Space) : ‖velocity i p‖ ≤ maxSpeed := by
  rw [velocity,norm_smul,Real.norm_of_nonneg (by unfold SI.scale; positivity : 0 ≤ SI.scale i)]
  exact (mul_le_mul_of_nonneg_left (SI.speed_le i p) (by unfold SI.scale; positivity)).trans
    (Finset.single_le_sum (f := fun j => SI.scale j*SI.light)
      (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) Spatial.light_pos.le) (Finset.mem_univ _))

theorem velocity_cont (i : Fin 4) : Continuous (velocity i) :=
  (continuous_const (y:=SI.scale i)).smul (SI.speed_smooth i).continuous

theorem velocity_energy (i : Fin 4) (p : Space) :
    ‖velocity i p‖^2 = Fusion.keV*SI.velWeight i p := by
  rw [velocity,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,SI.scale,
    Real.sq_sqrt (div_nonneg (SI.mass_pos i).le (by norm_num)),SI.raw_si,SI.v_eq,SI.velWeight]

theorem physical_finite (th : Spatial.Thermal σ a.p P u) (i : Fin 4) (t : ℝ) (z : Space) :
    IsFiniteMeasure (SI.phase (σ.u i) t z) := by
  rw [Operation.phase th]
  exact isFiniteMeasure_withDensity_ofReal (((Measure.ae_count_iff.mp
    (L1.integrable_coeFn (Operation.restore u t z)).prod_right_ae
      i.castSucc.castSucc).const_mul _).hasFiniteIntegral)

theorem population_finite (x : Rel.Kernel.Zone a c n) (ht : t ∈ Retain.I) (i : Fin 4) :
    IsFiniteMeasure (SI.population x ht i) := by
  rw [← Operation.population]
  exact Operation.finite x ht i

theorem velocity_int (i : Fin 4) {μ : Measure Space} [IsFiniteMeasure μ] :
    Integrable (velocity i) μ :=
  Integrable.of_bound (velocity_cont i).aestronglyMeasurable maxSpeed (ae_of_all _ (speed i))

theorem j_eq (σ : SI.System W) (i : Fin 4) (t : ℝ) (z : Space) :
    σ.meter.j i t z = ∫ p, velocity i p ∂SI.phase (σ.u i) t z := by
  change SI.scale i • σ.flux i t z = _
  rw [σ.phase_flux]
  unfold velocity
  rw [integral_smul]

theorem raw_eq (σ : SI.System W) (i : Fin 4) (t : ℝ) (z : Space) :
    σ.meter.raw i t z = ∫ p, ‖velocity i p‖^2 ∂SI.phase (σ.u i) t z := by
  simp_rw [σ.phase_raw,velocity_energy,integral_const_mul]

theorem raw_error (th : Spatial.Thermal σ a.p P u) (ht : t ∈ Retain.I)
    (x : Rel.Kernel.Zone a c n) (i : Fin 4) (z : Space) :
    |σ.meter.raw i t z - 10^20*n*(Fusion.keV*SI.vel x t i)| ≤
      10^20*maxSpeed^2*‖Operation.restore u t z - (inventory x).cell t‖ := by
  have b (p : Space) : |‖velocity i p‖^2| ≤ maxSpeed^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (speed i p) _
  have k := weight_error (φ:=fun p => ‖velocity i p‖^2) th ht x i ((velocity_cont i).norm.pow 2).measurable b z
  simp_rw [velocity_energy,integral_const_mul,SI.pop_vel] at k
  rw [σ.phase_raw]
  exact k

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
