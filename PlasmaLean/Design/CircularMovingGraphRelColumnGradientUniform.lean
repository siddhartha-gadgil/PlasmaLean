/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGradientPrice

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

variable {V : Fin 6 → ℝ → ℝ} {h a ε C B : ℝ} {rate : Fin 6 → ℝ}

def PriceBound (V : Fin 6 → ℝ → ℝ) (ε B t : ℝ) :=
  ∀ h ∈ Ioc 0 ε, ∀ a ∈ Icc (0:ℝ) 1,
    (∀ i, Integrable (price r V a h i t)) ∧
    (∑ i, ∫ x, price r V a h i t x) ≤ B

def UniformGradient (rate : Fin 6 → ℝ) (B : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    PriceBound r (fun _ _ => 1) 1 B t ∧
    ∀ n, PriceBound r (collisionWeights rate n) (dyadicScale n) (B*(1+log (1/dyadicScale n))) t

theorem price_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε B : ℝ} {V : Fin 6 → ℝ → ℝ} {t : ℝ},
      (∀ i, Weight ε (V i)) → ε ≤ 1 → 0 ≤ B →
      (∀ s : Y, ‖s‖ ≤ ε → translated r V t s ≤ B * ‖s‖) →
      PriceBound r V ε (C*B) t := by
  obtain ⟨C,c,b⟩ := grad_bound r
  refine ⟨exp 1*C,by positivity,?_⟩
  intro ε B V t w e d g h p a q
  obtain ⟨i,j⟩ := b w e d g h p
  have k (m : Fin 6) := price_slice r w (p.1.trans_le p.2) q p.1 m t (i m)
  refine ⟨fun m => (k m).1,(Finset.sum_le_sum (s:=Finset.univ) fun m _ => (k m).2).trans ?_⟩
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left j (exp_pos _).le

theorem active_weight (rate : Fin 6 → ℝ) (n : ℕ) (i : Fin 6) :
    Weight (dyadicScale n) (collisionWeights rate n i) := by
  unfold collisionWeights
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem gradient_estimate (b : 0 ≤ B) (w : Translations r rate B) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformGradient r rate C := by
  obtain ⟨D,d,k⟩ := price_bound r
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [w.flat,w.active] with t x y
  refine ⟨k (fun _ => one_weight 1) le_rfl b x,fun n => ?_⟩
  have g : dyadicScale n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have j := log_nonneg ((one_le_div (show 0 < dyadicScale n by unfold dyadicScale; positivity)).mpr g)
  rw [mul_assoc D]
  exact k (active_weight rate n) g (by positivity) (y n)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Variation
