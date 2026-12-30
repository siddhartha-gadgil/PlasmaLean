/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpecies

/-! # The velocity moment entering Maxwell's equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
variable {q l P Rₘ C : ℝ} {J : Space} {S : Space →ₗ[ℝ] Space} {f : Densities}

open Average

def electricMap : Space →L[ℝ] MaxwellGroup.Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := electric
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [electric]
      map_smul' := by
        intro r x
        ext i
        fin_cases i <;> simp [electric,Complex.real_smul] }

def meanVelocity (g : Space → ℝ) (m : ℝ) :=
  ∫ p, g p • V m p

namespace Envelope

variable {g : Space → ℝ} {m : ℝ} (b : Envelope Rₘ C g) (hm : 0 < m)

include b hm

theorem velocity_int : Integrable (fun p => g p • V m p) :=
  (b.continuous.smul (V_smooth hm).continuous).integrable_of_hasCompactSupport b.compact.smul_right

theorem velocity_test (x : Space) :
    ⟪x,meanVelocity g m⟫ = flux g m x := by
  rw [meanVelocity,← integral_inner (b.velocity_int hm),flux]
  apply integral_congr_ae
  filter_upwards with p
  rw [real_inner_smul_right,Profile.speedVector,shellK,add_sub_cancel,V,Collision.H]

theorem electric_test (q : ℝ) :
    (∫ p, g p • (q • electric (V m p))) = electricMap (q • meanVelocity g m) := by
  rw [map_smul,meanVelocity,← electricMap.integral_comp_comm (b.velocity_int hm),
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  rw [map_smul,smul_comm]
  rfl

end Envelope

theorem Densities.Good.vector {n : ℝ} (b : f.Good Rₘ C)
    (h : Exact (calibrated z) q n P J S f) :
    q • (meanVelocity f.D (masses 0) + meanVelocity f.T (masses 1) -
      meanVelocity f.E (masses 2)) = J := by
  apply ext_inner_left ℝ
  intro x
  rw [real_inner_smul_right,inner_sub_right,inner_add_right,
    b.2.1.velocity_test (masses_pos 0),b.2.2.1.velocity_test (masses_pos 1),
    b.2.2.2.velocity_test (masses_pos 2),real_inner_comm J x]
  exact h.current x

theorem Densities.Good.weighted {n : ℝ} (b : f.Good Rₘ C)
    (h : Exact (calibrated z) q n P J S f) :
    (∫ y, f.val y • Flight.Species.weight masses (charges q) y ∂Flight.Species.μ) = electric J := by
  have c : Continuous (fun y => f.val y • Flight.Species.weight masses (charges q) y) :=
    b.continuous.smul (Flight.Species.weight_cont masses (charges q) masses_pos)
  have k : HasCompactSupport (fun y => f.val y • Flight.Species.weight masses (charges q) y) :=
    b.compact.smul_right
  rw [integral_prod _ (c.integrable_of_hasCompactSupport k),integral_count]
  have e := b.vector z h
  rw [smul_sub,smul_add] at e
  have m := congrArg electricMap e
  rw [map_sub,map_add] at m
  refine Eq.trans ?_ m
  simp [Fin.sum_univ_succ,val,Flight.Species.weight,charges]
  rw [b.2.1.electric_test (masses_pos 0),b.2.2.1.electric_test (masses_pos 1)]
  simp only [map_smul,integral_neg,b.2.2.2.electric_test (masses_pos 2),sub_eq_add_neg,add_assoc]

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
