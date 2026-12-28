/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMoments

/-! # Frozen Lorentz impulse for the six-species release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

variable {m t σ : ℝ}


variable {a : Rel.Kernel.Preparation} {c N : ℝ} (z : Rel.Kernel.Zone a c N)

private theorem continuous_kernel (hm : 0 < m) (σ : ℝ) {E B : Space}
    (he : E 2 = 0) (hb : B 2 = 0) : Continuous (kernel m σ E B) := by
  have c := (V_smooth hm).continuous
  have u : Continuous (H m) := by unfold H; fun_prop
  unfold kernel
  simp_rw [response_eq hm _ _ _ he hb]
  exact Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) u
    (fun p => (H_pos hm p).ne'))

/-- The first response with free streaming and source-free Maxwell
evolution, using the six launch densities. This is a frozen model,
with no claim about the remainder in a coupled evolution. -/
def impulse (e : ℝ) (left : Bool) (X Y : Space) (t : ℝ) :=
  ∑ i : Fin 6, (charges e i)^2 *
    ∫ p, distribution z N (i,p) * (∫ s in (0:ℝ)..t, beam (masses i) left X Y s p)

theorem beam_mean (i : Fin 6) (ht : 0 ≤ t) (left : Bool) (X Y : Space) :
    (∫ p, distribution z N (i,p) * (∫ s in (0:ℝ)..t, beam (masses i) left X Y s p)) =
      N * (t^2/2 * ((fanE X Y 1) * (massMoment (masses i) (initialLaw z i) -
        diagonal (masses i) (initialLaw z i) 1) + (sign left * fanB X Y 0) *
          diagonal (masses i) (initialLaw z i) 1)) := by
  have hm := masses_pos i
  have he : fanE X Y 2 = 0 := rfl
  have hb : fanB X Y 2 = 0 := rfl
  have := initial_finite z i
  simp_rw [beam_time hm ht left X Y]
  rw [dist_eval z N i (fun p => t^2/2 * kernel (masses i) (sign left) (fanE X Y) (fanB X Y) p)
    (measurable_const.mul
    (continuous_kernel hm (sign left) he hb).measurable),integral_const_mul,
    kernel_average hm (initial_spherical z i) he hb]

theorem impulse_eq (e : ℝ) (ht : 0 ≤ t) (left : Bool) (X Y : Space) :
    impulse z e left X Y t =
      t^2/2 * (fanE X Y 1 * (total z e - transverseMoment z e) +
        (sign left * fanB X Y 0) * transverseMoment z e) := by
  unfold impulse total transverseMoment
  simp_rw [fun i => beam_mean z i ht left X Y]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem from_left (e : ℝ) (ht : 0 ≤ t) (X Y : Space) :
    impulse z e true X Y t = t^2/4 * (total z e * Y 0 - reduced z e * X 0) := by
  rw [impulse_eq z e ht]
  simp [fanE,fanB,reduced,sign]
  ring

theorem from_right (e : ℝ) (ht : 0 ≤ t) (X Y : Space) :
    impulse z e false X Y t = t^2/4 * (reduced z e * Y 0 - total z e * X 0) := by
  rw [impulse_eq z e ht]
  simp [fanE,fanB,reduced,sign]
  ring

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
