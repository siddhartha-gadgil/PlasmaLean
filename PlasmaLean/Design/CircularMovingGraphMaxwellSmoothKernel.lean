/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothFeedback
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Spatial regularization of Maxwell feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

abbrev Current := Lp (α:=Space) Fiber 1 volume

structure Kernel where
  f : Space → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  even : ∀ x, f (-x) = f x

namespace Kernel

variable (k : Kernel)

theorem shift_mem (y : Space) (w : Fiber) :
    MemLp (fun x => k.f (x-y) • w) 2 volume := by
  have m : MemLp (fun x => k.f x • w) 2 (volume : Measure Space) :=
    (k.smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport k.compact.smul_right
  exact m.comp_measurePreserving (measurePreserving_sub_right volume y)

def shift (y : Space) (w : Fiber) : State := (k.shift_mem y w).toLp _

theorem shift_ae (y : Space) (w : Fiber) :
    ∀ᵐ x, k.shift y w x = k.f (x-y) • w := (k.shift_mem y w).coeFn_toLp

theorem shift_smul (y : Space) (w : Fiber) (c : ℝ) : k.shift y (c • w) = c • k.shift y w := by
  apply Lp.ext
  filter_upwards [k.shift_ae y (c • w),k.shift_ae y w,Lp.coeFn_smul c (k.shift y w)] with x a b d
  rw [a,d,Pi.smul_apply,b,smul_comm]

theorem shift_sub (y : Space) (w v : Fiber) : k.shift y (w-v) = k.shift y w - k.shift y v := by
  apply Lp.ext
  filter_upwards [k.shift_ae y (w-v),k.shift_ae y w,k.shift_ae y v,
    Lp.coeFn_sub (k.shift y w) (k.shift y v)] with x a b d e
  rw [a,e,Pi.sub_apply,b,d,smul_sub]

def size := Real.sqrt (∫ x, ‖k.f x‖^2)

theorem shift_norm (y : Space) (w : Fiber) : ‖k.shift y w‖ = k.size * ‖w‖ := by
  unfold size
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    ← inner_self_eq_norm_sq (𝕜:=ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _),
    ← integral_sub_right_eq_self (fun x => ‖k.f x‖ ^ 2) y,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [k.shift_ae y w] with x h
  rw [h,inner_self_eq_norm_sq,norm_smul,mul_pow]


theorem shift_cont : Continuous (fun p : Space × Fiber => k.shift p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let T := tsupport k.f ×ˢ Metric.closedBall p.1 1
  let K := (fun q : Space × Space => q.1 + q.2) '' T
  have cp : IsCompact K := (k.compact.prod (isCompact_closedBall p.1 1)).image (by fun_prop)
  obtain ⟨M,hM⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  let C := M * (‖p.2‖+1)
  have e (q : Space × Fiber) (a : dist q.1 p.1 ≤ 1) (b : dist q.2 p.2 ≤ 1) (x : Space) :
      ‖k.f (x-q.1) • q.2‖ ≤ K.indicator (fun _ => C) x := by
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,norm_smul]
      exact mul_le_mul (hM _) (by linarith [norm_sub_norm_le q.2 p.2,dist_eq_norm q.2 p.2])
        (norm_nonneg _) ((norm_nonneg _).trans (hM 0))
    have z : k.f (x-q.1) = 0 := by
      by_contra u
      exact h ⟨(x-q.1,q.1),⟨subset_tsupport _ u,a⟩,sub_add_cancel _ _⟩
    simp [h,z]
  have i : Integrable (K.indicator (fun _ => (2*C)^2)) volume :=
    (integrable_indicator_iff cp.measurableSet).mpr (integrableOn_const cp.measure_lt_top.ne)
  refine l2lim (f:=fun q x => k.f (x-q.1) • q.2)
    (Eventually.of_forall fun q => k.shift_ae q.1 q.2) ?_ i ?_
  · filter_upwards [k.shift_ae p.1 p.2] with x h
    rw [h]
    exact (((k.smooth.continuous.comp (continuous_const.sub continuous_fst)).smul
      continuous_snd).tendsto p)
  filter_upwards [Metric.closedBall_mem_nhds p one_pos] with q h
  filter_upwards [k.shift_ae p.1 p.2] with x hx
  rw [hx]
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff] at h
  have b := e q h.1 h.2 x
  have a := e p (by simp) (by simp) x
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add b a)) 2).trans ?_
  by_cases j : x ∈ K <;> simp [j,two_mul]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
