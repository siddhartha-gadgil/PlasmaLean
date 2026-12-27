/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse

/-! # Projection of a current onto the normal variable on a finite ball -/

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
open scoped RealInnerProductSpace ContDiff

/-- Keep the full normal coordinate while removing transverse dependence. -/
def foot (n x : Space) := ⟪x,n⟫ • n

theorem foot_cont (n : Space) : Continuous (foot n) :=
  by unfold foot; fun_prop

theorem foot_shift {n y : Space} (e : ⟪y,n⟫ = 0) (x : Space) :
    foot n (x+y) = foot n x := by simp [foot,inner_add_left,e]

theorem foot_bound {n : Space} (p : ‖n‖ = 1) (x : Space) : ‖foot n x‖ ≤ ‖x‖ := by
  rw [foot,norm_smul,p,mul_one,Real.norm_eq_abs]
  simpa only [p,mul_one] using abs_real_inner_le_norm x n

variable (k : MaxwellGroup.Kernel) (n : Space) (R : ℝ)

def line (J : Current) (x : Space) := k.observe (k.source J) (foot n x)

theorem line_bound (J : Current) (x : Space) : ‖line k n J x‖ ≤ k.size^2 * ‖J‖ := by
  rw [sq,mul_assoc]
  exact (k.observe_bound _ _).trans (mul_le_mul_of_nonneg_left (k.source_bound J)
    (sqrt_nonneg _))

theorem line_sub (J H : Current) (x : Space) :
    line k n (J-H) x = line k n J x - line k n H x := by
  unfold line
  rw [k.source_sub]
  unfold MaxwellGroup.Kernel.observe
  rw [← integral_sub (k.observe_int _ _) (k.observe_int _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (k.source J) (k.source H)] with z e
  rw [e,Pi.sub_apply,smul_sub]

theorem line_int (J : Current) :
    Integrable ((closedBall (0:Space) R).indicator (line k n J)) := by
  have c := (k.observe_smooth (k.source J)).continuous.comp (foot_cont n)
  exact (c.continuousOn.integrableOn_compact (isCompact_closedBall _ R)).integrable_indicator
    measurableSet_closedBall

def project (J : Current) : Current := (line_int k n R J).toL1 _

theorem project_ae (J : Current) :
    ⇑(project k n R J) =ᵐ[volume] (closedBall (0:Space) R).indicator (line k n J) :=
  (line_int k n R J).coeFn_toL1

theorem project_real {J : Current} (r : RealCurrent J) : RealCurrent (project k n R J) := by
  filter_upwards [project_ae k n R J] with z e
  rw [e]
  by_cases h : z ∈ closedBall (0:Space) R
  · rw [indicator_of_mem h]
    exact k.observe_real (k.source_real r) _
  rw [indicator_of_notMem h,map_zero]

theorem project_sub (J H : Current) : project k n R (J-H) = project k n R J - project k n R H := by
  apply Lp.ext
  filter_upwards [project_ae k n R (J-H),project_ae k n R J,project_ae k n R H,
    Lp.coeFn_sub (project k n R J) (project k n R H)] with z c a b l
  rw [l,Pi.sub_apply,c,a,b]
  by_cases h : z ∈ closedBall (0:Space) R
  · simp only [indicator_of_mem h,line_sub]
  simp only [indicator_of_notMem h,sub_zero]

def projectionBound (k : MaxwellGroup.Kernel) (R : ℝ) := volume.real (closedBall (0:Space) R) * k.size^2

theorem project_bound (J : Current) : ‖project k n R J‖ ≤ projectionBound k R * ‖J‖ := by
  rw [L1.norm_eq_integral_norm]
  have i : IntegrableOn (fun _ => k.size^2 * ‖J‖) (closedBall (0:Space) R) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  apply (integral_mono_ae (L1.integrable_coeFn _).norm
    (i.integrable_indicator measurableSet_closedBall) _).trans
  · rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,
      projectionBound,mul_assoc]
  filter_upwards [project_ae k n R J] with z e
  rw [e]
  by_cases h : z ∈ closedBall (0:Space) R
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact line_bound k n J z
  simp only [indicator_of_notMem h,norm_zero,le_refl]

theorem project_cont : Continuous (project k n R) := by
  refine LipschitzWith.continuous (K := (projectionBound k R).toNNReal)
    (LipschitzWith.of_dist_le_mul ?_)
  intro J H
  rw [dist_eq_norm,dist_eq_norm,← project_sub]
  exact (project_bound k n R _).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
