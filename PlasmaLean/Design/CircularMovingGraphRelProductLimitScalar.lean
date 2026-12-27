/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitInput

/-! # Bounded scalar convergence for local reaction observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {a a' b : ℕ → X → ℝ} {f f' g : X → ℝ}

/-- Local L¹ convergence with a uniform essential bound, retaining the
integrability of each scalar observable and the limiting observable. -/
structure StrongScalar (σ : Measure X) (a : ℕ → X → ℝ) (f : X → ℝ) : Prop where
  seq : ∀ n, Integrable (a n) σ
  limit : Integrable f σ
  bound : ∃ B : ℝ, 0 ≤ B ∧ (∀ n, ∀ᵐ x ∂σ, ‖a n x‖ ≤ B) ∧ ∀ᵐ x ∂σ, ‖f x‖ ≤ B
  one : Tendsto (fun n => normOne σ (a n - f)) atTop (𝓝 0)

namespace StrongScalar

/-- The same sequence converges strongly in local L². -/
theorem square (h : StrongScalar σ a f) : SquareLimit σ a f := by
  obtain ⟨B,_,s,l⟩ := h.bound
  refine square_of_bound (C := B+B) (fun n => (h.seq n).sub h.limit) ?_ h.one
  intro n
  filter_upwards [s n,l] with x i j
  exact (norm_sub_le _ _).trans (add_le_add i j)

/-- Passing from jointly measurable phase representatives to the physical
fiber changes none of the estimates. -/
theorem congr (h : StrongScalar σ a f) (i : ∀ n, a n =ᵐ[σ] a' n) (j : f =ᵐ[σ] f') :
    StrongScalar σ a' f' := by
  refine ⟨fun n => (h.seq n).congr (i n),h.limit.congr j,?_,h.one.congr' ?_⟩
  · obtain ⟨B,p,s,l⟩ := h.bound
    refine ⟨B,p,fun n => ?_,?_⟩
    · filter_upwards [s n,i n] with x b e
      rwa [← e]
    · filter_upwards [l,j] with x b e
      rwa [← e]
  · filter_upwards with n
    exact integral_congr_ae (((i n).sub j).mono fun _ e => congrArg norm e)

/-- The product of two convergent uniformly bounded observations is again
strongly convergent. This also applies to a common activation. -/
theorem mul (h : StrongScalar σ a f) (k : StrongScalar σ b g) :
    StrongScalar σ (fun n x => a n x * b n x) (fun x => f x * g x) := by
  obtain ⟨A,p,s,l⟩ := h.bound
  obtain ⟨B,q,v,m⟩ := k.bound
  refine ⟨fun n => (h.seq n).mul_bdd (k.seq n).aestronglyMeasurable (v n),
    h.limit.mul_bdd k.limit.aestronglyMeasurable m,⟨A*B,mul_nonneg p q,?_,?_⟩,?_⟩
  · intro n
    filter_upwards [s n,v n] with x y z
    rw [norm_mul]
    exact mul_le_mul y z (norm_nonneg _) p
  · filter_upwards [l,m] with x y z
    rw [norm_mul]
    exact mul_le_mul y z (norm_nonneg _) p
  have d := (k.one.const_mul A).add (h.one.const_mul B)
  rw [mul_zero,mul_zero,add_zero] at d
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => norm_nonneg _) ?_ d
  filter_upwards with n
  have i := ((h.seq n).mul_bdd (k.seq n).aestronglyMeasurable (v n)).sub
    (h.limit.mul_bdd k.limit.aestronglyMeasurable m)
  have u := ((k.seq n).sub k.limit).norm.const_mul A
  have w := ((h.seq n).sub h.limit).norm.const_mul B
  unfold normOne
  rw [← integral_const_mul A,← integral_const_mul B,← integral_add u w]
  refine integral_mono_ae i.norm (u.add w) ?_
  filter_upwards [s n,m] with x y z
  simp only [Pi.sub_apply]
  rw [show a n x * b n x - f x * g x =
    a n x * (b n x-g x) + g x * (a n x-f x) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right y (norm_nonneg _))
    (mul_le_mul_of_nonneg_right z (norm_nonneg _))

/-- Almost-everywhere convergence with a uniform bound on a finite
space-time region is sufficient as well. -/
theorem of_ae [IsFiniteMeasure σ] (i : ∀ n, AEStronglyMeasurable (a n) σ)
    (j : AEStronglyMeasurable f σ) {B : ℝ} (p : 0 ≤ B)
    (s : ∀ n, ∀ᵐ x ∂σ, ‖a n x‖ ≤ B) (l : ∀ᵐ x ∂σ, ‖f x‖ ≤ B)
    (h : ∀ᵐ x ∂σ, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    StrongScalar σ a f := by
  refine ⟨fun n => Integrable.of_bound (i n) B (s n),Integrable.of_bound j B l,
    ⟨B,p,s,l⟩,?_⟩
  have d := tendsto_integral_of_dominated_convergence (μ := σ)
    (F := fun n x => ‖(a n - f) x‖) (f := fun _ => (0:ℝ)) (fun _ => B+B)
    (fun n => ((i n).sub j).norm) (integrable_const _) (fun n => ?_) ?_
  · simpa only [normOne,integral_zero] using d
  · filter_upwards [s n,l] with x u v
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add u v)
  · exact h.mono fun _ e => tendsto_iff_norm_sub_tendsto_zero.mp e

/-- Bounded local moments pass to integrated observables. -/
theorem integral (h : StrongScalar σ a f) :
    Tendsto (fun n => ∫ x, a n x ∂σ) atTop (𝓝 (∫ x, f x ∂σ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h.one
  filter_upwards with n
  rw [← integral_sub (h.seq n) h.limit]
  exact norm_integral_le_integral_norm _

end StrongScalar

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
