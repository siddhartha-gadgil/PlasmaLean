/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyRegime

/-! # Angularly averaged transfer and net electron energy loss -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Grey


open Bath

/-- Directions carry the unit probability measure from Euclidean solid
angle. All rays propagate at the speed of light in these coordinates. -/
def velocity (n : Direction) := SI.light • (n : Space)

theorem velocity_norm (n : Direction) : ‖velocity n‖ = SI.light := by
  simp [velocity,norm_smul,Real.norm_of_nonneg light_pos.le]

theorem velocity_cont : Continuous velocity := by unfold velocity; fun_prop

namespace Medium

variable (m : Medium)

def mean (b t : ℝ) (z : Space) :=
  ∫ n, m.intensity b t z (velocity n) ∂isotropic

def loss (b t : ℝ) (z : Space) := m.emission t z - m.rate t z * m.mean b t z

theorem initial_mean (b : ℝ) (z : Space) : m.mean b 0 z = b := by
  simp [mean,launch]

theorem direction_cont (b t : ℝ) (z : Space) :
    Continuous (fun n => m.intensity b t z (velocity n)) :=
  m.continuous_intensity b continuous_const velocity_cont continuous_const

end Medium

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L t : ℝ} (r : Regime m S R L)
include r

theorem integrable (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    Integrable (fun n => m.intensity (S 0) t z (velocity n)) isotropic :=
  .of_bound (m.direction_cont _ _ _).aestronglyMeasurable (L+R)
    (ae_of_all _ fun _ => r.intensity_upper ht _ _)

theorem mean_cont (z : Space) : ContinuousOn (fun t => m.mean (S 0) t z) (Icc (0:ℝ) 10) :=
  continuousOn_of_dominated
    (F:=fun t n => m.intensity (S 0) t z (velocity n)) (μ:=isotropic)
    (fun _ _ => (m.direction_cont _ _ _).aestronglyMeasurable)
    (fun _ h => ae_of_all _ fun _ => r.intensity_upper h _ _)
    (integrable_const (L+R)) (ae_of_all _ fun _ =>
      (m.continuous_intensity _ continuous_const continuous_const continuous_id).continuousOn)

theorem loss_cont (z : Space) : ContinuousOn (fun t => m.loss (S 0) t z) (Icc (0:ℝ) 10) := by
  have cz : Continuous (fun t : ℝ => (t,z)) := by fun_prop
  exact (m.cj.comp cz).continuousOn.sub ((m.ca.comp cz).continuousOn.mul (r.mean_cont z))

theorem mean_bound (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    |m.mean (S 0) t z - S t| ≤ R := by
  have h := norm_integral_le_of_norm_le_const (μ:=isotropic)
    (f:=fun n => m.intensity (S 0) t z (velocity n) - S t) (C:=R)
    (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs]
      exact (r.intensity_bound ht z _).2)
  rw [integral_sub (r.integrable ht z) (integrable_const _)] at h
  simpa [Medium.mean,Real.norm_eq_abs] using h

theorem loss_bound (ht : t ∈ Icc (0:ℝ) 10) (z : Space) :
    |m.loss (S 0) t z| ≤ m.rate t z * R := by
  rw [Medium.loss,r.balance t ht,← mul_sub,abs_mul,
    abs_of_pos (r.positive t ht z),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (r.mean_bound ht z) (r.positive t ht z).le

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
