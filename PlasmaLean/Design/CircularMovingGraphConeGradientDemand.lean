/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeGradientLocal
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientCompact

/-! # Direct peak comparison for mollified planar gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Cone
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Bath.Burn.Rel Bath.Burn.Rel.Mild Bath.Burn.Rel.Mild.Column
open Bath.Burn.Rel.Kernel Bath.Burn.Rel.Kernel.Local Bath.Burn.Rel.Kernel.Local.Reaction
open Flight Flight.Species Change.Variation Change.Multiplier

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {V : Fin 6 → ℝ → ℝ} {a h ε B t : ℝ} {α : Fin 6 → ℝ}

def demand (f : Box) (V : Fin 6 → ℝ → ℝ) (R a h t : ℝ) (y : Change.Y) :=
  if |y.1| ≤ R then f.column t y.1 * unweightedLine r V a h t y else 0

def envelopeFactor (R : ℝ) := exp (√(1+R^2))

theorem demand_meas (f : Box) (w : ∀ i, Weight ε (V i))
    (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1) (R : ℝ) :
    Measurable (Function.uncurry (demand r f V R a h)) := by
  have u : Measurable (fun z : ℝ × Change.Y => summed r V a h z.1 z.2) :=
    Finset.measurable_fun_sum _ fun i _ => price_meas r w (p.1.trans_le p.2) q.1 p.1 i
  have b := Change.beta_smooth.continuous.measurable
  have i : Measurable (fun z : ℝ × Change.Y => unweightedLine r V a h z.1 z.2) := by
    have j := u.div (b.comp measurable_snd.fst)
    simpa only [Pi.div_def,Function.comp_def,summed_eq,mul_div_cancel_left₀ _ (Change.beta_pos _).ne'] using j
  have c : Measurable (fun z : ℝ × Change.Y => f.column z.1 z.2.1) :=
    f.col_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  unfold Function.uncurry demand
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (c.mul i) measurable_const

theorem demand_nonneg (f : Box) (w : ∀ i, Weight ε (V i))
    (R a h t : ℝ) (y : Change.Y) : 0 ≤ demand r f V R a h t y := by
  have j := summed_pos r w a h t y
  rw [summed_eq] at j
  unfold demand
  split
  · exact mul_nonneg (f.col_pos _ _) (nonneg_of_mul_nonneg_right j (Change.beta_pos _))
  exact le_rfl

theorem demand_bound (f : Box) (w : ∀ i, Weight ε (V i))
    (g : PriceBound r V ε B t) (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1) (R : ℝ) :
    Integrable (demand r f V R a h t) ∧
      (∫ y, demand r f V R a h t y) ≤ envelopeFactor R * B * f.peak t := by
  obtain ⟨i,b⟩ := g h p a q
  have u : Integrable (summed r V a h t) := integrable_finsetSum Finset.univ fun j _ => i j
  have j : (∫ y, summed r V a h t y) ≤ B := by
    unfold summed
    rw [integral_finsetSum _ (fun j _ => i j)]
    exact b
  have k : ∀ᵐ y : Change.Y, demand r f V R a h t y ≤
      envelopeFactor R * f.peak t * summed r V a h t y := by
    have fg : ∀ᵐ y : Change.Y, f.column t y.1 ≤ f.peak t :=
      Measure.quasiMeasurePreserving_fst.ae (f.peak_upper t)
    filter_upwards [fg] with y hy
    have y₀ := summed_pos r w a h t y
    have dp : 0 ≤ envelopeFactor R := (exp_pos _).le
    unfold demand
    split
    next z =>
      have k : 1 ≤ envelopeFactor R * Change.beta y.1 := by
        unfold envelopeFactor Change.beta
        rw [← exp_add,one_le_exp_iff]
        have sq : y.1^2 ≤ R^2 := by rw [← sq_abs]; gcongr
        exact neg_le_iff_add_nonneg'.mp (by simp; gcongr)
      rw [summed_eq] at y₀ ⊢
      have v₀ := nonneg_of_mul_nonneg_right y₀ (Change.beta_pos _)
      exact (mul_le_mul_of_nonneg_right hy v₀).trans
        ((le_mul_of_one_le_left (mul_nonneg (f.peak_nonneg _) v₀) k).trans_eq (by ring))
    exact mul_nonneg (mul_nonneg dp (f.peak_nonneg _)) y₀
  have y₁ := u.const_mul (envelopeFactor R * f.peak t)
  have y₂ := y₁.mono' (demand_meas r f w p q R).of_uncurry_left.aestronglyMeasurable
    (k.mono fun y hy => (Real.norm_of_nonneg (demand_nonneg r f w R a h t y)).le.trans hy)
  refine ⟨y₂,(integral_mono_ae y₂ y₁ k).trans ?_⟩
  rw [integral_const_mul,mul_right_comm _ B]
  exact mul_le_mul_of_nonneg_left j (mul_nonneg (exp_pos _).le (f.peak_nonneg _))

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
