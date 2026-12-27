/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionLaw
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationDirection
/-! # Joint Lipschitz calculus for the direct physical sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
open Change.Variation

variable {η ε C L : ℝ} {v : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
    {U : ℝ → Cell}

def totalA (η : ℝ) (v : Fin 6 → ℝ → ℝ) (F : Fin 6 → Y → ℝ) :=
  ∑ i, A η (v i) (F i)

structure Data (L C : ℝ) (U : ℝ → Cell) (F : Fin 6 → Y → ℝ) : Prop where
  slot : ∀ i, Slot L C (F i)
  rep : ∀ᵐ z, ∀ i, ∀ᵐ x, U z (i,x) = F i (z,x)

theorem normal_one {v : ℝ → ℝ} {F : Y → ℝ} (f : Slot L C F)
    (h : Variation.Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
    (s : ℝ) (d : ‖s‖ ≤ η) :
    modulus (Variation.base (fun _ => 1)) F (s,0) ≤ (1+L^2)*Variation.slope*η*A η v F := by
  have g : ‖(s,(0:Space))‖ ≤ η := by simpa [Prod.norm_def] using d
  have i := f.shift_int h (p.trans_le q) (g.trans (q.trans l))
  apply le_trans _ (show (1+L^2)*modulus (Variation.base v) F (s,0) ≤ _ from
    (mul_le_mul_of_nonneg_left (f.directional h p q l g) (by positivity :
      0 ≤ 1+L^2)).trans_eq (by ring))
  unfold modulus
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ (fun y => mul_nonneg
    (show 0 ≤ Variation.base (fun _ => 1) y by unfold Variation.base; simpa using (beta_pos _).le)
    (abs_nonneg _))) (i.1.const_mul _)
  filter_upwards with y
  rw [← mul_assoc]
  by_cases u : L < ‖y.2‖
  · simp [f.off y u,f.off (y+(s,0)) (by simpa)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [Variation.base,Variation.base,mul_left_comm,mul_one]
  apply le_mul_of_one_le_right (beta_pos _).le
  rcases h with rfl|rfl
  · rw [w,Compensated.w,← div_eq_mul_inv,le_div_iff₀ (by have := p.trans_le q; positivity)]
    have a := le_of_not_gt u
    nlinarith [norm_nonneg y.2]
  nlinarith [sq_nonneg L]

theorem Data.normal (f : Data L C U F) (h : ∀ i, Variation.Weight ε (v i))
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) (s : ℝ) (d : ‖s‖ ≤ η) :
    Integrable (fun z => beta z * ‖U (z+s)-U z‖) ∧
    (∫ z, beta z * ‖U (z+s)-U z‖) ≤ (1+L^2)*Variation.slope*η*totalA η v F := by
  let H := fun i (y : Y) => Variation.base (fun _ => 1) y * |F i (y+(s,0))-F i y|
  have g : ‖(s,(0:Space))‖ ≤ η := by simpa [Prod.norm_def] using d
  have a (i : Fin 6) : Integrable (H i) ((volume : Measure ℝ).prod volume) :=
    ((f.slot i).shift_int (ε:=ε) (Or.inr rfl) (p.trans_le q) (g.trans (q.trans l))).1
  have e : (fun z => beta z * ‖U (z+s)-U z‖) =ᵐ[volume]
      (fun z => ∑ i, ∫ x, H i (z,x)) := by
    filter_upwards [f.rep,(measurePreserving_add_right volume s).quasiMeasurePreserving.ae
      f.rep] with z m n
    have j := (memLp_one_iff_integrable.mp (Lp.memLp (U (z+s)-U z))).norm
    rw [fiber_one,integral_prod _ j,integral_count,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [m i,n i,species_ae (Lp.coeFn_sub (U (z+s)) (U z)) i] with x b c t
    change beta z * ‖(U (z+s) - U z : Cell) (i,x)‖ = H i (z,x)
    rw [t,Pi.sub_apply,b,c]
    simp [H,Variation.base,Real.norm_eq_abs]
  have a' := fun i (_ : i ∈ Finset.univ) => (a i).integral_prod_left
  refine ⟨(integrable_finsetSum _ a').congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_finsetSum _ a',totalA,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_prod _ (a i)]
  exact normal_one (f.slot i) (h i) p q l s d

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
