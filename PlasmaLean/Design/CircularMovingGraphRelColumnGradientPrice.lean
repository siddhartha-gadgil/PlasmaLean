/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientFull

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

variable {V : Fin 6 → ℝ → ℝ} {h a ε : ℝ}

/-- Normal scale zero means that the normal variable is unsmoothed. -/
def price (V : Fin 6 → ℝ → ℝ) (a h : ℝ) (i : Fin 6) (t : ℝ) (x : Y) :=
  if a = 0 then gradCost r V t h i x else full a h (V i) (speciesPhase r i t) x

theorem phase_pos (i : Fin 6) (t : ℝ) (x : Y) : 0 ≤ speciesPhase r i t x :=
  indicator_nonneg (fun y _ => ((r.solution.bounds.phase i).2 _ y).1) _

theorem price_pos (w : ∀ i, Weight ε (V i)) (a h : ℝ) (i : Fin 6) (t : ℝ) (x : Y) :
    0 ≤ price r V a h i t x := by
  unfold price gradCost full
  split <;> exact mul_nonneg ((w i).base_nonneg _) (norm_nonneg _)

theorem price_meas (w : ∀ i, Weight ε (V i)) (p : 0 < ε) (q : 0 ≤ a)
    (j : 0 < h) (i : Fin 6) : Measurable (Function.uncurry (price r V a h i)) := by
  have c : Measurable (fun z : ℝ × Y => base (V i) z.2) :=
    ((w i).base_cont p).measurable.comp measurable_snd
  rcases q.eq_or_lt with k|k
  · unfold Function.uncurry price
    simp only [← k,ite_true]
    exact c.mul (momentumGrad_meas (species_meas r i) (species_slot r i) (phase_pos r i) j).norm.measurable
  unfold Function.uncurry price
  simp only [ite_eq_right k.ne']
  exact c.mul (productGrad_meas (species_meas r i) (species_local r i) k j).norm.measurable

theorem price_slice (w : ∀ i, Weight ε (V i)) (p : 0 < ε) (q : a ∈ Icc 0 1)
    (j : 0 < h) (i : Fin 6) (t : ℝ) (g : Integrable (gradCost r V t h i)) :
    Integrable (price r V a h i t) ∧
    (∫ x, price r V a h i t x) ≤ exp 1 * ∫ x, gradCost r V t h i x := by
  have m : Measurable (price r V a h i t) := (price_meas r w p q.1 j i).of_uncurry_left
  rcases q.1.eq_or_lt with k|k
  · have z : price r V a h i t = gradCost r V t h i := by funext x; simp [price,← k]
    rw [z]
    exact ⟨g,le_mul_of_one_le_left (integral_nonneg fun x =>
      mul_nonneg ((w i).base_nonneg _) (norm_nonneg _)) (one_le_exp_iff.mpr zero_le_one)⟩
  have z : price r V a h i t = full a h (V i) (speciesPhase r i t) := by
    funext x; simp [price,k.ne']
  rw [z] at m ⊢
  exact full_bound (species_slot r i t) (phase_pos r i t) (species_local r i t)
    k j q.2 (w i) m g

def slicePrice (V : Fin 6 → ℝ → ℝ) (a h : ℝ) (i : Fin 6) (s : ℝ × ℝ) :=
  ∫ p : Space, price r V a h i s.1 (s.2,p)

theorem slicePrice_meas (w : ∀ i, Weight ε (V i)) (p : 0 < ε) (q : 0 ≤ a)
    (j : 0 < h) (i : Fin 6) : Measurable (slicePrice r V a h i) := by
  have m : Measurable (fun z : (ℝ × ℝ) × Space => price r V a h i z.1.1 (z.1.2,z.2)) :=
    (price_meas r w p q j i).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact m.stronglyMeasurable.integral_prod_right.measurable

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
