/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationAccepted

public import PlasmaLean.Design.CircularMovingGraphRelKernelCut

/-! # Extending the radial correlation estimate to a measurable majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open Filter Topology
open scoped ContDiff

/-- Uniformly bounded smooth radial approximation suffices, without
uniform control of the derivatives of the transition layers. -/
def Approx (f : Space → ℝ) : Prop :=
  ∃ F : ℕ → Space → ℝ,
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧
      (∃ g : ℝ → ℝ, ∀ x, F n x = g ‖x‖) ∧ (∀ x, F n x ∈ Icc (0:ℝ) 16.9)) ∧
    ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

def coef (f : Space → ℝ) := (∫ x, f x * centeredRadius x ∂standard) / (3/2)

theorem corr_limit {f : Space → ℝ} {F : ℕ → Space → ℝ}
    (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (m : ∀ n, Measurable (F n)) (b : ∀ n x, ‖F n x‖ ≤ 16.9)
    (l : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    {t : ℝ} (ht : t^2 ≤ 1) :
    Tendsto (fun n => correlation (F n) t) atTop (𝓝 (correlation f t)) := by
  let y := fun p : Space × Space => t • p.1 + √(1-t^2) • p.2
  let H := fun (g : Space → ℝ) (p : Space × Space) => g p.1 * g (y p)
  have cy : Continuous y := by unfold y; fun_prop
  have e (g : Space → ℝ) (mg : Measurable g) (sg : Integrable (fun x => g x ^ 2) standard) :
      correlation g t = ∫ p, H g p ∂standard.prod standard :=
    (integral_prod _ (mix_integrable mg sg mg sg ht)).symm
  have s (n) : Integrable (fun x => F n x ^ 2) standard := by
    refine Integrable.of_bound ((m n).pow_const 2).aestronglyMeasurable (16.9^2) ?_
    exact ae_of_all _ fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (b _ _) _
  rw [e f mf sf]
  simp_rw [fun n => e (F n) (m n) (s n)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 16.9*16.9)
    (fun n => (((m n).comp measurable_fst).mul ((m n).comp cy.measurable)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with p
    unfold H
    rw [norm_mul]
    exact mul_le_mul (b _ _) (b _ _) (norm_nonneg _) (by norm_num)
  exact ae_of_all _ fun p => (l p.1).mul (l (y p))


theorem corr_pair_step {f : Space → ℝ} (app : Approx f)
    (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : a+b=1)
    (pair : a^2+b^2 ≤ 0.522) (four : a^4+b^4 ≤ 0.16) :
    let m := ∫ x, f x ∂standard
    correlation f a + correlation f b ≤
      2*m^2+0.16*(correlation f 1-m^2)+0.362*((3/2)*(coef f)^2) := by
  obtain ⟨F,h,l⟩ := app
  have m (n) := (h n).1.continuous.measurable
  have bF (n x) : ‖F n x‖ ≤ 16.9 := by
    rw [Real.norm_of_nonneg ((h n).2.2.2 x).1]
    exact ((h n).2.2.2 x).2
  have p := corr_limit mf sf m bF l (t := a) (by nlinarith)
  have q := corr_limit mf sf m bF l (t := b) (by nlinarith)
  have w := corr_limit mf sf m bF l (t := 1) (by norm_num)
  have mean : Tendsto (fun n => ∫ x, F n x ∂standard) atTop (𝓝 (∫ x, f x ∂standard)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 16.9)
      (fun n => (m n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (bF n)) (ae_of_all _ l)
  have cd : Tendsto (fun n => coef (F n)) atTop (𝓝 (coef f)) := by
    unfold coef
    apply Tendsto.div_const
    refine tendsto_integral_of_dominated_convergence (fun x => 16.9*‖centeredRadius x‖)
      (fun n => ((m n).mul centeredRadius_meas).aestronglyMeasurable)
      ((centeredRadius_lp.integrable (by norm_num)).norm.const_mul _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bF _ _) (norm_nonneg _)
    exact ae_of_all _ fun x => (l x).mul_const _
  exact le_of_tendsto_of_tendsto (p.add q)
    ((((mean.pow 2).const_mul 2).add ((w.sub (mean.pow 2)).const_mul 0.16)).add
      (((cd.pow 2).const_mul (3/2)).const_mul 0.362)) (Eventually.of_forall (fun n => by
        obtain ⟨c,sp,r,_⟩ := h n
        obtain ⟨sc,C,bd⟩ := radialRest_regular (c.of_le (by simp)) sp
          (∫ x, F n x ∂standard) (coef (F n))
        exact correlation_pair ((c.continuous.pow 2).integrable_of_hasCompactSupport
          (by simp only [sq]; exact sp.mul_right)) rfl (by unfold coef; ring)
          r sc bd ha hb u pair four))

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
