/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageMoments
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Current and charge for Maxwell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped FourierTransform




open Kernel.Local

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {P M m : ℝ}
  {u : ℕ → X → Space → ℝ} {f : X → Space → ℝ}

/-- Electric current density in units of unit charge. -/
def current (P m : ℝ) (f : X → Space → ℝ) (x : X) :=
  ∫ p, f x p • V m p ∂ν P

omit [MeasurableSpace X] in
theorem current_bound (hm : 0 < m) {x : X}
    (bx : Integrable (f x) (ν P) ∧ normOne (ν P) (f x) ≤ M) :
    ‖current P m f x‖ ≤ M ∧ ∀ j, current P m f x j =
      Kernel.Local.average (ν P) (fun p => V m p j) f x := by
  have b : ∀ p, ‖f x p • V m p‖ ≤ ‖f x p‖ := fun p => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (V_bound hm _)
  have i : Integrable (fun p => f x p • V m p) (ν P) :=
    bx.1.norm.mono' (bx.1.aestronglyMeasurable.smul (continuous_V hm).aestronglyMeasurable)
      (Eventually.of_forall b)
  refine ⟨(norm_integral_le_integral_norm _).trans
    ((integral_mono i.norm bx.1.norm b).trans bx.2),fun j => ?_⟩
  unfold current Kernel.Local.average
  rw [← show ∫ p, (f x p • V m p) j ∂ν P = (∫ p, f x p • V m p ∂ν P) j from
    (EuclideanSpace.proj j).integral_comp_comm i]
  simp [mul_comm]

theorem current_measurable (hm : 0 < m) (a : Phase μ (ν P) M f) :
    Measurable (current P m f) := by
  have b : Measurable (fun w : X × Space => f w.1 w.2 • V m w.2) :=
    a.joint.smul ((continuous_V hm).measurable.comp measurable_snd)
  exact b.stronglyMeasurable.integral_prod_right.measurable


/-- Strong local L² convergence of particle number and vector current. -/
theorem maxwell_moments [IsFiniteMeasure μ] (hm : 0 < m)
    (a : ∀ n, Phase μ (ν P) M (u n)) (b : Phase μ (ν P) M f)
    (lim : ∀ᵐ x ∂μ, ∀ φ : Space → ℝ, Continuous φ →
      Tendsto (fun n => Kernel.Local.average (ν P) φ (u n) x) atTop
        (𝓝 (Kernel.Local.average (ν P) φ f x))) :
    Tendsto (fun n => ∫ x, ‖(∫ p, u n x p ∂ν P) - ∫ p, f x p ∂ν P‖^2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, ‖current P m (u n) x - current P m f x‖^2 ∂μ) atTop (𝓝 0) := by
  constructor
  · simpa only [Kernel.Local.average,one_mul] using
      moments a b lim (fun _ => 1) continuous_const 2 (by norm_num)
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (M+M)^2)
    (fun n => (((current_measurable hm (a n)).sub (current_measurable hm b)).norm.pow_const
      2).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [(a n).box,b.box] with x hx hy
    rw [Real.norm_eq_abs,abs_pow,abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add
      (current_bound hm hx).1 (current_bound hm hy).1)) _
  filter_upwards [ae_all_iff.mpr (fun n => (a n).box),b.box,lim] with x hx hy t
  have r : ∀ j, Tendsto (fun n => (current P m (u n) x j - current P m f x j)^2)
      atTop (𝓝 0) := by
    intro j
    have v := t (fun p => V m p j) ((PiLp.continuous_apply 2 _ j).comp (continuous_V hm))
    simp_rw [fun n => (current_bound hm (hx n)).2 j,(current_bound hm hy).2 j]
    simpa using (v.sub_const (Kernel.Local.average (ν P) (fun p => V m p j) f x)).pow 2
  simp_rw [EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (f := fun j n => (current P m (u n) x j - current P m f x j)^2)
    (a := fun _ => 0) (fun j _ => r j)
