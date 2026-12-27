/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakLimit

/-! # A fixed smooth transverse disk for scalar current tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open Cone
open Cone

def diskBump : ContDiffBump (0 : Tangent) := ⟨1/2,1,by norm_num,by norm_num⟩

def diskLift (ψ : ℝ → ℝ) (x : Space) := diskBump.normed volume (lateral x) * ψ (x 2)

theorem disk_inside {ψ : ℝ → ℝ} {x : Space} (a : diskLift ψ x ≠ 0) : ‖lateral x‖ ≤ 1 := by
  have e : lateral x ∈ Function.support (diskBump.normed volume) :=
    fun h => a (by rw [diskLift,h,zero_mul])
  rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff] at e
  exact e.le

theorem disk_cont {ψ : ℝ → ℝ} (c : Continuous ψ) : Continuous (diskLift ψ) :=
  ((diskBump.contDiff_normed (n:=1)).continuous.comp
    ((WithLp.continuous_fst _ _ _).comp Lateral.split.continuous)).mul
    (c.comp (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous)

theorem disk_compact {ψ : ℝ → ℝ} (k : HasCompactSupport ψ) : HasCompactSupport (diskLift ψ) := by
  have c : Continuous (Function.uncurry stack) :=
    Lateral.split.symm.continuous.comp (by fun_prop : Continuous (WithLp.toLp 2 : Tangent × ℝ → _))
  refine HasCompactSupport.intro
    (((isCompact_closedBall (0:Tangent) 1).prod k).image c) ?_
  intro x hx
  by_contra n
  exact hx ⟨(lateral x,x 2),⟨mem_closedBall_zero_iff.mpr (disk_inside n),
    subset_tsupport ψ (fun e => n (by rw [diskLift,e,mul_zero]))⟩,stack_lateral _⟩

theorem disk_integral {ψ F : ℝ → ℝ} (i : Integrable (fun y => ψ y * F y)) :
    (∫ x, diskLift ψ x * F (x 2)) = ∫ y, ψ y * F y := by
  have int : Integrable (diskBump.normed volume) :=
    (diskBump.contDiff_normed (n:=1)).continuous.integrable_of_hasCompactSupport diskBump.hasCompactSupport_normed
  have c : Continuous (Function.uncurry stack) := Lateral.split.symm.continuous.comp (by fun_prop : Continuous (WithLp.toLp 2 : Tangent × ℝ → _))
  have inj : Function.Injective (Function.uncurry stack) := fun _ _ h => WithLp.toLp_injective _ (Lateral.split.symm.injective h)
  rw [← stack_preserving.integral_comp (c.measurable.measurableEmbedding inj)]
  simp only [Function.uncurry,diskLift,lateral_stack,stack_axis,
    mul_assoc]
  rw [integral_prod _ (int.mul_prod i)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const,diskBump.integral_normed,one_mul]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
