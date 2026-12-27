/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientSummed

/-! # Gradient estimates for product smoothing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Multiplier

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {V : Fin 6 → ℝ → ℝ} {h a ε C : ℝ}

def unweightedLine (V : Fin 6 → ℝ → ℝ) (a h t : ℝ) (y : Y) :=
  ∑ i, V i ‖y.2‖ * ‖if a = 0 then momentumGrad h (speciesPhase r i t) y
    else productGrad a h (speciesPhase r i t) y‖

theorem summed_eq (a h t : ℝ) (y : Y) :
    summed r V a h t y = beta y.1 * unweightedLine r V a h t y := by
  unfold summed unweightedLine
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold price
  split <;> simp only [gradCost,full,base,mul_assoc]

/-- Every measurable multiplier error dominated on a compact normal interval by an
integrable function of time times the weighted momentum derivatives. -/
theorem compact_multiplier (w : ∀ i, Weight ε (V i))
    (g : ∀ᵐ t ∂volume.restrict (Ioc 0 T), PriceBound r V ε C t)
    (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1)
    {b : ℝ → ℝ} (m : IntegrableOn b (Ioc 0 T)) (R : ℝ)
    (F : ℝ × Y → ℝ) (mf : AEStronglyMeasurable F ((volume.restrict (Ioc 0 T)).prod volume))
    (dom : ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Y),
      |F z| ≤ if |z.2.1| ≤ R then |b z.1| * unweightedLine r V a h z.1 z.2 else 0) :
    let ν := (volume.restrict (Ioc 0 T)).prod (volume : Measure Y)
    Integrable F ν ∧ (∫ z, |F z| ∂ν) ≤ exp (√(1+R^2)) * (C * ∫ t in Ioc 0 T, |b t|) := by
  intro ν
  obtain ⟨i,j⟩ := summed_bound r w g p q m
  let D := exp (√(1+R^2))
  let G := fun z : ℝ × Y => |b z.1| * summed r V a h z.1 z.2
  have d₀ : 0 ≤ D := (exp_pos _).le
  have ub : ∀ᵐ z ∂ν, |F z| ≤ D*G z := by
    filter_upwards [dom] with z hz
    have y := summed_pos r w a h z.1 z.2
    refine hz.trans ?_
    split
    next u =>
      have k : 1 ≤ D * beta z.2.1 := by
        unfold D beta
        rw [← exp_add,one_le_exp_iff]
        have sq : z.2.1^2 ≤ R^2 := by rw [← sq_abs]; gcongr
        exact neg_le_iff_add_nonneg'.mp (by simp; gcongr)
      rw [summed_eq] at y
      have v₀ := nonneg_of_mul_nonneg_right y (beta_pos _)
      unfold G
      rw [summed_eq]
      exact (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) v₀) k).trans_eq (by ring)
    exact mul_nonneg d₀ (mul_nonneg (abs_nonneg _) y)
  have k := i.const_mul D
  have r₁ := k.mono' mf (by simpa only [Real.norm_eq_abs] using ub)
  exact ⟨r₁,(integral_mono_ae r₁.abs k ub).trans (by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left j d₀)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
