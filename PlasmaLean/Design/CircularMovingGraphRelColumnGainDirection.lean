/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainBudget

/-! # Weighted pair variation of either physical daughter -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {P : Parameters} {C L : ℝ} {out : Outcome} {θ : Cell → ℝ}

/-- Every representative of the measured gain obeys the same bound. The
constant is independent of the chosen support and amplitude of the representative. -/
theorem directional (a : ProductChart out) (o : Channel out) (t : Annular out)
    (c : 0 ≤ C) (b : ActivationBound P C L θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε R B : ℝ} {V : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
      {U : ℝ → Cell} {G : Y → ℝ} {W : ℝ → ℝ} {s : Y},
      Direct.Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      (∀ i, Variation.Weight ε (V i)) → Variation.Weight ε W →
      0 < η → η ≤ ε → ε ≤ 1 → ‖s‖ ≤ η → Variation.Slot R B G →
      (∀ᵐ z, ∀ᵐ x, G (z,x) = daughter P out θ (U z) x) →
      modulus (Variation.base W) G s ≤ K * η * (1+Variation.total η V F) := by
  obtain ⟨D,d,j⟩ := cell_bound a o t c b
  obtain ⟨H,h,r⟩ := budget_bound L
  refine ⟨D*H,mul_nonneg d h,?_⟩
  intro η ε R B V F U G W s f g m v p q l hs u e
  obtain ⟨i,k⟩ := r f m p q l ((norm_fst_le s).trans hs)
  have n := (u.shift_int v (p.trans_le q) (hs.trans (q.trans l))).1
  unfold modulus
  rw [Measure.volume_eq_prod,integral_prod _ n]
  apply le_trans _ ((mul_le_mul_of_nonneg_left k d).trans_eq (by ring))
  rw [← integral_const_mul]
  apply integral_mono_ae (Integrable.integral_prod_left n) (i.const_mul D)
  have z := (measurePreserving_add_right volume s.1).quasiMeasurePreserving
  filter_upwards [f.rep,g,z.ae g,e,z.ae e] with y yf k w l₁ l₂
  have b₀ := error_congr (show input (U y) 0 =ᵐ[volume] fun x => F 0 (y,x) from yf 0) η
  have b₁ := error_congr (show input (U y) 1 =ᵐ[volume] fun x => F 1 (y,x) from yf 1) η
  have w' := j k w v p (q.trans l) ((norm_snd_le s).trans hs)
  rw [b₀,b₁] at w'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left w' (beta_pos y).le).trans_eq ?_)
  · rw [← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [l₁,(measurePreserving_add_right volume s.2).quasiMeasurePreserving.ae l₂]
      with x u₁ u₂
    change beta y * W ‖x‖ * |G (y+s.1,x+s.2)-G (y,x)| = _
    rw [u₁,u₂,mul_assoc]
  unfold budget errors
  ring

theorem pair_bound (a : ProductChart out) (o : Channel out) (t : Annular out)
    (c : 0 ≤ C) (b : ActivationBound P C L θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε R B : ℝ} {V : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}
      {U : ℝ → Cell} {G : Y → ℝ} {W : ℝ → ℝ},
      Direct.Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      (∀ i, Variation.Weight ε (V i)) → Variation.Weight ε W →
      0 < η → η ≤ ε → ε ≤ 1 → Variation.Slot R B G →
      (∀ᵐ z, ∀ᵐ x, G (z,x) = daughter P out θ (U z) x) →
      Variation.A η W G ≤ K * (1+Variation.total η V F) := by
  obtain ⟨K,k,b⟩ := directional a o t c b
  refine ⟨K,k,?_⟩
  intro η ε R B V F U G W f g m v p q l a r
  apply le_trans (a.kernel_estimate v p q l (Variation.kernel_rectangle p)
    (B:=K * η * (1+Variation.total η V F)) (fun _ h => b f g m v p q l h a r))
  rw [rectangle_integral p p]
  exact le_of_eq (by field_simp)

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
