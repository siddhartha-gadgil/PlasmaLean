/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientUniform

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

variable {V : Fin 6 → ℝ → ℝ} {h a ε C t : ℝ}

def summed (V : Fin 6 → ℝ → ℝ) (a h t : ℝ) (y : Y) :=
  ∑ i, price r V a h i t y

theorem summed_pos (w : ∀ i, Weight ε (V i)) (a h t : ℝ) (y : Y) :
    0 ≤ summed r V a h t y :=
  Finset.sum_nonneg fun i _ => price_pos r w _ _ i _ _

theorem summed_bound (w : ∀ i, Weight ε (V i))
    (g : ∀ᵐ t ∂volume.restrict (Ioc 0 T), PriceBound r V ε C t)
    (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1)
    {b : ℝ → ℝ} (m : IntegrableOn b (Ioc 0 T)) :
    let G := fun z : ℝ × Y => |b z.1| * summed r V a h z.1 z.2
    let ν := (volume.restrict (Ioc 0 T)).prod (volume : Measure Y)
    Integrable G ν ∧ (∫ z, G z ∂ν) ≤ C * ∫ t in Ioc 0 T, |b t| := by
  intro G ν
  have k : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      Integrable (fun y => G (t,y)) ∧ (∫ y, G (t,y)) ≤ C * |b t| := by
    filter_upwards [g] with t ht
    obtain ⟨i,j⟩ := ht h p a q
    have u := integrable_finsetSum Finset.univ (fun i₀ _ => i i₀)
    refine ⟨u.const_mul |b t|,?_⟩
    unfold G summed
    dsimp only
    rw [integral_const_mul,integral_finsetSum _ (fun i₀ _ => i i₀),mul_comm C]
    exact mul_le_mul_of_nonneg_left j (abs_nonneg _)
  have g₀ : ∀ x, 0 ≤ G x := fun x => mul_nonneg (abs_nonneg _) (summed_pos r w _ _ _ _)
  have j : AEStronglyMeasurable G ν := by
    have u : Measurable (fun z : ℝ × Y => summed r V a h z.1 z.2) :=
      Finset.measurable_fun_sum _ fun i _ => price_meas r w (p.1.trans_le p.2) q.1 p.1 i
    exact (m.abs.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul u.aestronglyMeasurable
  have f : Integrable G ν := by
    refine (integrable_prod_iff j).mpr ⟨k.mono fun _ y => y.1,?_⟩
    simp_rw [Real.norm_of_nonneg (g₀ _)]
    refine (m.abs.const_mul C).mono' j.integral_prod_right' ?_
    filter_upwards [k] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun y => g₀ (t,y))]
    exact ht.2
  refine ⟨f,?_⟩
  unfold ν
  rw [integral_prod _ f,← integral_const_mul]
  exact integral_mono_ae f.integral_prod_left (m.abs.const_mul _) (k.mono fun _ ht => ht.2)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
