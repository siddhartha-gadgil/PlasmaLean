/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPair
public import PlasmaLean.Design.CircularMovingGraphRelColumnIdentify

/-! # Weak approximation by a positive kernel of shrinking radius -/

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
variable {g ψ : Space → ℝ} {r : ℝ}

def smear (g ψ : Space → ℝ) (y : Space) := ∫ x, g (y-x) * ψ x

theorem smear_swap (b : Bump g r) (c : Continuous ψ) (k : HasCompactSupport ψ)
    {U : Space → ℝ} (i : Integrable U) :
    (∫ x, ψ x * ∫ y, g (y-x) * U y) = ∫ y, smear g ψ y * U y := by
  obtain ⟨C,d⟩ := k.exists_bound_of_continuous c
  have j : Integrable (fun p : Space × Space => g (p.1-p.2) * U p.1)
      (volume.prod volume) := by
    have a := i.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      ((b.regular.continuous.comp continuous_neg).integrable_of_hasCompactSupport (μ:=volume)
        (b.compact.comp_homeomorph (Homeomorph.neg Space)))
    have l := Measure.measurePreserving_swap (μ:=(volume : Measure Space)) (ν:=(volume : Measure Space))
    refine (l.integrable_comp_of_integrable a).congr ?_
    filter_upwards with p
    change U p.1 * g (-(p.2-p.1)) = _
    rw [neg_sub,mul_comm]
  have a := j.mul_bdd (c.comp continuous_snd).aestronglyMeasurable
    (ae_of_all _ fun z => d z.2)
  have e : Integrable (fun p : Space × Space => ψ p.2 * (g (p.1-p.2) * U p.1))
      (volume.prod volume) := a.congr (ae_of_all _ fun _ => mul_comm _ _)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f:=fun x y => ψ x * (g (y-x) * U y)) e.swap]
  apply integral_congr_ae
  filter_upwards with y
  rw [smear,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem smear_eq (g ψ : Space → ℝ) :
    smear g ψ = convolution g ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  rw [← convolution_flip]
  rfl

theorem smear_bound (b : Bump g r) {D : ℝ} (d : ∀ x, ‖ψ x‖ ≤ D) (y : Space) :
    ‖smear g ψ y‖ ≤ D := by
  have i := b.regular.continuous.integrable_of_hasCompactSupport (μ:=volume) b.compact
  rw [smear_eq,convolution_def]
  refine (norm_integral_le_of_norm_le (i.mul_const D) (ae_of_all _ fun x => ?_)).trans ?_
  · change ‖g x * ψ (y-x)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (b.pos x)]
    exact mul_le_mul_of_nonneg_left (d _) (b.pos x)
  rw [integral_mul_const,b.mass,one_mul]

theorem smear_limit {G : ℕ → Space → ℝ} {u : ℕ → ℝ} (b : ∀ n, Bump (G n) (u n))
    (hu : Tendsto u atTop (𝓝 0)) (c : Continuous ψ) (x : Space) :
    Tendsto (fun n => smear (G n) ψ x) atTop (𝓝 (ψ x)) := by
  simp_rw [smear_eq]
  refine convolution_tendsto_right (g:=fun _ => ψ) (φ:=G)
    (Eventually.of_forall fun n => (b n).pos) (Eventually.of_forall fun n => (b n).mass)
    ?_ (Eventually.of_forall fun _ => c.aestronglyMeasurable)
    (c.continuousAt.tendsto.comp tendsto_snd) tendsto_const_nhds
  rw [tendsto_smallSets_iff]
  intro s hs
  obtain ⟨ε,pe,e⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [hu.eventually (gt_mem_nhds pe)] with n hn y hy
  exact e (mem_ball_zero_iff.mpr (((b n).support y hy).trans_lt hn))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
