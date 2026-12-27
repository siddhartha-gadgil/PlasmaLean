/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationQuadratic

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace


def centeredRadius (x : Space) : ℝ := ‖x‖^2 - 3/2

theorem centeredRadius_meas : Measurable centeredRadius := by unfold centeredRadius; fun_prop

theorem centeredRadius_mean : (∫ x, centeredRadius x ∂standard) = 0 := by
  have u : Integrable (fun y : Space => ‖y‖^2) standard :=
    Integrable.of_integral_ne_zero (by rw [standard_norm_sq]; norm_num)
  unfold centeredRadius
  rw [integral_sub u (integrable_const _),standard_norm_sq]
  simp

theorem centeredRadius_var : (∫ x, centeredRadius x ^ 2 ∂standard) = 3/2 := by
  have e : (∫ y : Space, (‖y‖^2)^2 ∂standard) = 15/4 := by
    simpa [energyAt] using energy_second 1
  have i : Integrable (fun y : Space => (‖y‖^2)^2) standard :=
    Integrable.of_integral_ne_zero (by rw [e]; norm_num)
  have j : Integrable (fun y : Space => ‖y‖^2) standard :=
    Integrable.of_integral_ne_zero (by rw [standard_norm_sq]; norm_num)
  have a (x : Space) : centeredRadius x^2 = (‖x‖^2)^2 - (3*‖x‖^2 - 9/4) := by
    unfold centeredRadius; ring
  have ij : Integrable (fun y : Space => 3*‖y‖^2 - 9/4) standard :=
    (j.const_mul 3).sub (integrable_const _)
  simp_rw [a]
  rw [integral_sub i ij,integral_sub (j.const_mul 3) (integrable_const _),
    integral_const_mul,e,standard_norm_sq,integral_const,probReal_univ,one_smul]
  norm_num

theorem centeredRadius_sq : Integrable (fun x => centeredRadius x ^ 2) standard :=
  Integrable.of_integral_ne_zero (by rw [centeredRadius_var]; norm_num)

theorem centeredRadius_lp : MemLp centeredRadius 2 standard :=
  (memLp_two_iff_integrable_sq centeredRadius_meas.aestronglyMeasurable).mpr centeredRadius_sq

theorem correlation_add {f g : Space → ℝ} {t : ℝ} (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (mg : Measurable g) (sg : Integrable (fun x => g x ^ 2) standard)
    (ht : t^2 ≤ 1) :
    correlation (fun x => f x + g x) t = correlation f t + correlation g t +
      2 * ∫ x, f x * mixMean t g x ∂standard := by
  let L := fun p : Space × Space => t • p.1 + √(1-t^2) • p.2
  let W := fun (u v : Space → ℝ) (p : Space × Space) => u p.1 * v (L p)
  have i : Integrable (W f f) (standard.prod standard) := mix_integrable mf sf mf sf ht
  have j : Integrable (W g g) (standard.prod standard) := mix_integrable mg sg mg sg ht
  have k : Integrable (W f g) (standard.prod standard) := mix_integrable mf sf mg sg ht
  have l : Integrable (W g f) (standard.prod standard) := mix_integrable mg sg mf sf ht
  have z : Integrable (fun p => W f f p + W g g p) (standard.prod standard) := i.add j
  have y : Integrable (fun p => W f g p + W g f p) (standard.prod standard) := k.add l
  have w : Integrable (W (fun x => f x + g x) (fun x => f x + g x)) (standard.prod standard) := by
    refine (z.add y).congr (ae_of_all _ fun p => ?_)
    simp only [W,Pi.add_apply]
    ring
  have h (p : Space × Space) :
      W (fun x => f x + g x) (fun x => f x + g x) p =
      W f f p + W g g p + (W f g p + W g f p) := by unfold W; ring
  have e := integral_prod _ w
  conv at e => lhs; simp only [h]
  rw [integral_add z y,integral_add i j,integral_add k l,integral_prod _ i,
    integral_prod _ j,integral_prod _ k,integral_prod _ l] at e
  have sym := mixMean_symm mf sf mg sg ht
  have es : (∫ x, ∫ y, W g f (x,y) ∂standard ∂standard) =
      ∫ x, f x * mixMean t g x ∂standard := by
    rw [sym]
    unfold W L mixMean
    simp_rw [integral_const_mul,mul_comm (g _)]
  rw [es] at e
  change _ = correlation (fun x => f x + g x) t at e
  rw [← e,two_mul]
  unfold W L correlation mixMean
  simp_rw [integral_const_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
