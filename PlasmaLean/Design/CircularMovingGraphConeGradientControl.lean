/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphConeGradientDemand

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

theorem demand_eq (f : Box) (V : Fin 6 → ℝ → ℝ) (R a h t : ℝ) (y : Change.Y) :
    demand r f V R a h t y = ∫ x, if |y.1| ≤ R then
      beta x * f.val t y.1 x * unweightedLine r V a h t y else 0 := by
  by_cases g : |y.1| ≤ R
  · simp only [demand,g,ite_true,Box.column,col,integral_mul_const]
  simp [demand,g]

def ControlAt (f : Box) (V : Fin 6 → ℝ → ℝ) (ε B t : ℝ) : Prop :=
  ∀ R : ℝ, ∀ h ∈ Ioc 0 ε, ∀ a ∈ Icc (0:ℝ) 1,
    Integrable (demand r f V R a h t) ∧
    (∫ y, demand r f V R a h t y) ≤ envelopeFactor R * B * f.peak t

def Control (f : Box) (α : Fin 6 → ℝ) (B : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ControlAt r f (fun _ _ => 1) 1 B t ∧
    ∀ n, ControlAt r f (collisionWeights α n) (cutoff n) (B * scale n) t

theorem scale_eq (n : ℕ) : 1 + log (1/dyadicScale n) = scale n := by
  simp [dyadicScale,scale,Real.log_pow]

theorem control (f : Box) (g : UniformGradient r α B) :
    Control r f α B := by
  unfold Control
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [g] with t ht
  refine ⟨fun R _ p _ q => demand_bound r f (fun _ => one_weight 1) ht.1 p q R,
    fun n R _ p _ q => ?_⟩
  rw [← scale_eq]
  exact demand_bound r f (active_weight α n) (ht.2 n) p q R

theorem control_of_translations (f : Box) (b : 0 ≤ B) (w : Translations r α B) :
    ∃ C : ℝ, 0 ≤ C ∧ Control r f α C := by
  obtain ⟨C,p,g⟩ := gradient_estimate r b w
  exact ⟨C,p,control r f g⟩

theorem control_time (f : Box) (w : ∀ i, Weight ε (V i)) (R : ℝ)
    (g : ∀ᵐ t ∂volume.restrict (Icc 0 T), ControlAt r f V ε B t)
    (p : h ∈ Ioc 0 ε) (q : a ∈ Icc (0:ℝ) 1) :
    let ν := (volume.restrict (Icc 0 T)).prod (volume : Measure Change.Y)
    Integrable (Function.uncurry (demand r f V R a h)) ν ∧
    (∫ x, Function.uncurry (demand r f V R a h) x ∂ν) ≤
      envelopeFactor R * B * (∫ t in Icc 0 T, f.peak t) := by
  intro ν
  have m := demand_meas r f w p q R
  have j := (f.peak_integrable T).const_mul (envelopeFactor R * B)
  have i : Integrable (Function.uncurry (demand r f V R a h)) ν := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨g.mono fun t ht => (ht R h p a q).1,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (demand_nonneg r f w _ _ _ _ _)]
    apply j.mono' m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [g] with t ht
    simp only [Function.uncurry_apply_pair]
    rw [Real.norm_of_nonneg (integral_nonneg (demand_nonneg r f w _ _ _ _))]
    exact (ht R h p a q).2
  refine ⟨i,?_⟩
  unfold ν
  rw [integral_prod _ i,← integral_const_mul]
  exact integral_mono_ae i.integral_prod_left j (g.mono fun _ ht => (ht R h p a q).2)

end PlasmaLean.Circular.Construction.Flow.Persist.Cone
