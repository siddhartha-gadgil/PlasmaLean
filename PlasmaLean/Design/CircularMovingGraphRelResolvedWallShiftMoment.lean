/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTail

/-! # Trace of the compensated angular covariance in spatial coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

/-- Integrand of the limiting trace of the rescaled spatial variance.
Momentum is in keV/c and the velocity is in SI units. -/
def diffusivity (i : Fin 4) (p : Space) : ℝ := ‖p‖ ^ 3 * ‖SI.speed i p‖ ^ 2

theorem diffusivity_nonneg (i : Fin 4) (p : Space) : 0 ≤ diffusivity i p := by
  unfold diffusivity
  positivity

theorem diffusivity_bound (i : Fin 4) (p : Space) :
    diffusivity i p ≤ ‖p‖ ^ 3 * SI.light ^ 2 := by
  unfold diffusivity
  gcongr
  exact SI.speed_le i p

def coord (j : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j

theorem coord_le (j : Fin 3) : ‖coord j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x j

theorem coord_norm (x : Space) : (∑ j, (coord j x) ^ 2) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

def tracer (y : SI.System W) (i : Fin 4) (α r P : ℝ) (j : Fin 3) :=
  corrected y i (coord j) α r P

theorem tracer_mem (y : SI.System W) (i : Fin 4) (α : ℝ) (hr : 0 < r) (P : ℝ) (j : Fin 3) :
    tracer y i α r P j ∈ tests y i :=
  corrected_mem y i (coord j).contDiff α hr P

theorem tracer_rot (y : SI.System W) (i : Fin 4) (α r P : ℝ) (j k : Fin 3)
    (z : Kinetic.State) :
    (tracer y i α r P j).2.2 z k =
      gain α * weight i r P z.2.2 * axisVelocity k z.2.2 j := by
  have cv (p : Space) : coord j p = p j := rfl
  simp [tracer, corrected, scalar, Jet.product, radialJet, Orbit.Magnetic.moment,
    direction_value, (coord j).fderiv, mul_assoc, cv]

theorem axis_trace (p : Space) :
    (∑ j, ∑ k, axisVelocity k p j * axisVelocity k p j) = 2 * ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [axisVelocity]
  ring

def covTrace (y : SI.System W) (i : Fin 4) (α r P : ℝ) (z : Kinetic.State) :=
  ∑ j, rateCov y i (tracer y i α r P j) (tracer y i α r P j) z

theorem covTrace_eq (y : SI.System W) (i : Fin 4) (α r P : ℝ)
    (z : Kinetic.State) :
    covTrace y i α r P z =
      4 * frequency y i z * (gain α * weight i r P z.2.2) ^ 2 * ‖z.2.2‖ ^ 2 := by
  calc
    _ = 2 * frequency y i z * (gain α * weight i r P z.2.2) ^ 2 *
        ∑ j, ∑ k, axisVelocity k z.2.2 j * axisVelocity k z.2.2 j := by
      simp only [covTrace, rateCov, Jet.bracket, tracer_rot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by rw [axis_trace]; ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
