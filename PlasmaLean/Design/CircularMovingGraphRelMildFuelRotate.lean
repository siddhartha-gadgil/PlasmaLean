/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildFuel

/-! # Fuel bounds with radial scattering at arbitrary rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {x y : Total} {S : Set (Fin 6)} {M N C ρ δ T : ℝ}
  {F : ℝ → Total → Total}

theorem Capped.add (a : Capped S M x) (b : Capped S N y) :
    Capped S (M+N) (x+y) := by
  filter_upwards [a,b,Lp.coeFn_add x y] with z f g l j
  rw [l,Pi.add_apply]
  exact ⟨add_nonneg (f j).1 (g j).1,add_le_add (f j).2 (g j).2⟩

theorem Capped.smul (a : Capped S M x) (b : 0 ≤ ρ) :
    Capped S (ρ*M) (ρ • x) := by
  filter_upwards [a,Lp.coeFn_smul ρ x] with z f l j
  rw [l,Pi.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg b (f j).1,mul_le_mul_of_nonneg_left (f j).2 b⟩

variable {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

theorem Capped.mix (δ : ℝ) (a : Capped S C x) : Capped S C ((multi h δ).mix 1 x) := by
  let Y := multi h δ
  have w (k) := (Y.mp k).quasiMeasurePreserving.ae a
  filter_upwards [Y.mix_ae 1 x,ae_all_iff.mpr w] with z e l j
  change Y.mix 1 x z ∈ _
  rw [e]
  have r (k) : x (Y.phase k z) ∈ Icc 0 C := l k j
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (r k).1) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun k _ => (r k).2)).trans_eq ?_
  simp [Turn,Fintype.card_prod,mul_comm]

theorem Consumes.rotate (w : Consumes S C T ρ M N F) (d : 0 < δ) :
    Consumes S C T (ρ+δ⁻¹) M N (rotateGain h δ F) := by
  intro s hs u b c
  rw [add_mul]
  exact (w s hs u b c).add ((c.mix h δ).smul (inv_pos.mpr d).le)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
