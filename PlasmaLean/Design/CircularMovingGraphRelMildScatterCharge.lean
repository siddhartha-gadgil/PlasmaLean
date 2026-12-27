/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildScatter

/-! # Charge balance for the six rotated gains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable (q : Fin 6 → ℝ)

theorem charge_fiber (x : Total) :
    ∀ᵐ y, Integrable (fun z : Species.Momentum => x (y,z) * q z.1) Species.μ := by
  filter_upwards [(L1.integrable_coeFn x).prod_right_ae] with y i
  refine (i.norm.mul_const ‖q‖).mono' (i.aestronglyMeasurable.mul
    (((continuous_of_discreteTopology : Continuous q).comp continuous_fst).aestronglyMeasurable)) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

theorem density_add (x y : Total) (c : ℝ) :
    ∀ᵐ w, Species.density q (x + c • y) w = Species.density q x w + c*Species.density q y w := by
  filter_upwards [charge_fiber q x,charge_fiber q y,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add x (c • y)),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c y)] with w i j e g
  rw [Species.density,Species.density,Species.density,← integral_const_mul,
    ← integral_add i (j.const_mul c)]
  apply integral_congr_ae
  filter_upwards [e,g] with z a b
  change (x + c • y) (w,z) * _ = _
  rw [a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]

variable {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)) (δ : ℝ)

theorem density_mix (x : Total) :
    ∀ᵐ y, Species.density q ((multi h δ).mix 1 x) y = Species.density q x y := by
  let Y := multi h δ
  filter_upwards [charge_fiber q x,Measure.ae_ae_of_ae_prod (Y.mix_ae 1 x)] with y i e
  let W := fun z : Species.Momentum => x (y,z) * q z.1
  have j (k) : Integrable (W ∘ Y.run k) Species.μ :=
    ((Y.preserves k).integrable_comp i.aestronglyMeasurable).mpr i
  have l (k) : ∫ z, (W ∘ Y.run k) z ∂Species.μ = ∫ z, W z ∂Species.μ := by
    have b := integral_map (Y.preserves k).measurable.aemeasurable (f := W)
      (by rw [(Y.preserves k).map_eq];exact i.aestronglyMeasurable)
    rw [(Y.preserves k).map_eq] at b
    exact b.symm
  have a : (fun z : Species.Momentum => Y.mix 1 x (y,z) * q z.1) =ᵐ[Species.μ]
      (fun z => (∑ k, (W ∘ Y.run k) z)/6) := by
    filter_upwards [e] with z w
    rw [w,div_mul_eq_mul_div,Finset.sum_mul]
    rfl
  change Species.density q (Y.mix 1 x) y = ∫ z, W z ∂Species.μ
  rw [Species.density,integral_congr_ae a,integral_div,integral_finsetSum _ (fun k _ => j k)]
  simp_rw [l]
  simp [Turn,Fintype.card_prod]

variable {q} {T ρ M N : ℝ} {F : ℝ → Total → Total}

theorem Conserves.rotate (b : Conserves q T ρ M N F) :
    Conserves q T (ρ+δ⁻¹) M N (rotateGain h δ F) := by
  intro t ht x a
  filter_upwards [b t ht x a,density_mix q h δ x,
    density_add q (F t x) ((multi h δ).mix 1 x) δ⁻¹] with y l j i
  rw [rotateGain,i,l,j,add_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
