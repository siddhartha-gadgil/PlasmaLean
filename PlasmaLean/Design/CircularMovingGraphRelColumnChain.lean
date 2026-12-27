/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationSlot

/-! # Weighted translations from a countable family of variation bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

open MaxwellGroup Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Planar
open scoped NNReal

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {η ε : ℝ} {V : Fin 6 → ℝ → ℝ}


theorem chain {w f : Y → ℝ} (h : Comparable w f ε factor)
    (n : ℕ) (s : Y) (a : ‖s‖ ≤ ε) (b : (n:ℝ)*‖s‖ ≤ ε) :
    modulus w f ((n:ℝ) • s) ≤ (n:ℝ) * (factor * modulus w f s) := by
  induction n with
  | zero => simp [modulus]
  | succ n ih =>
    push_cast at b ⊢
    have u : (n:ℝ)*‖s‖ ≤ ε := by nlinarith [norm_nonneg s]
    have l : ‖(n:ℝ) • s‖ ≤ ε := by simpa [norm_smul] using u
    have j : ‖((n:ℝ)+1) • s‖ ≤ ε := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]; exact b
    have d : ((n:ℝ)+1) • s - (n:ℝ) • s = s := by rw [add_smul,one_smul,add_sub_cancel_left]
    have k := h.split l (by rw [d]; exact a) j
    rw [d] at k
    exact k.trans (by rw [add_mul,one_mul]; exact add_le_add (ih u) le_rfl)

def translated (V : Fin 6 → ℝ → ℝ) (t : ℝ) (s : Y) :=
  ∑ i, modulus (base (V i)) (speciesPhase r i t) s

theorem translated_step (h : ∀ i, Weight ε (V i)) (p : 0 < η)
    (q : η ≤ ε) (b : ε ≤ 1) (t : ℝ) (s : Y) (a : ‖s‖ ≤ ε) :
    translated r V t s ≤ factor * slope * variation r η V t * (‖s‖+η) := by
  have u := p.trans_le q
  have v := variation_nonneg r h p t
  have f := factor_pos
  have l := slope_pos
  by_cases z : s = 0
  · simp [translated,z,modulus]
    positivity
  have ps := norm_pos_iff.mpr z
  let n := ⌈‖s‖/η⌉₊
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos ps p))
  let y := (n:ℝ)⁻¹ • s
  have e : (n:ℝ) • y = s := smul_inv_smul₀ pn.ne' _
  have d : (n:ℝ)*‖y‖ = ‖s‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg pn.le] using congrArg norm e
  have j : ‖y‖ ≤ η := (mul_le_mul_iff_right₀ pn).mp
    (d.le.trans ((div_le_iff₀ p).mp (Nat.le_ceil _)))
  have k : (n:ℝ)*η ≤ ‖s‖+η :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos ps p).le).le p.le).trans_eq
      (by rw [add_mul,div_mul_cancel₀ _ p.ne',one_mul])
  unfold translated
  calc
    _ ≤ ∑ i, (n:ℝ) * (factor * modulus (base (V i)) (speciesPhase r i t) y) := by
      apply Finset.sum_le_sum
      intro i _
      have g := chain ((species_slot r i t).comparable (h i) u le_rfl b) n y
        (j.trans q) (d.le.trans a)
      rwa [e] at g
    _ ≤ (n:ℝ) * (factor * (slope * η * variation r η V t)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (variation_directional r h p q b t j) f.le) pn.le
    _ = factor * slope * variation r η V t * ((n:ℝ)*η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

variable {C δ : ℝ}

/-- Each width may have its own null set. Only countably many widths enter
the proof, and the resulting exceptional set is independent of displacement. -/
theorem translated_limit (h : ∀ i, Weight ε (V i)) (p : 0 < ε) (b : ε ≤ 1)
    (pd : 0 < δ) {G : ℝ → ℝ} (g : Tendsto G (𝓝[>] 0) (𝓝 C))
    (bound : ∀ η ∈ Ioc 0 (min ε δ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      variation r η V t ≤ G η) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s : Y, ‖s‖ ≤ ε →
      translated r V t s ≤ factor * slope * C * ‖s‖ := by
  obtain ⟨a,_,m,l⟩ := exists_seq_strictAnti_tendsto' (lt_min p pd)
  have w := g.comp (tendsto_nhdsWithin_iff.mpr ⟨l,Eventually.of_forall fun n => (m n).1⟩)
  have z : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, variation r (a n) V t ≤ G (a n) :=
    ae_all_iff.mpr fun n => bound _ ⟨(m n).1,(m n).2.le⟩
  filter_upwards [z] with t ht
  intro s hs
  have v := (w.const_mul (factor * slope)).mul (l.const_add ‖s‖)
  rw [add_zero] at v
  apply ge_of_tendsto v
  filter_upwards with n
  exact (translated_step r h (m n).1 ((m n).2.le.trans (min_le_left ..)) b t s hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ht n)
      (mul_nonneg factor_pos.le slope_pos.le)) (add_nonneg (norm_nonneg _) (m n).1.le))

def chainCost (C : ℝ) := factor*slope*C

theorem translated_bound (h : ∀ i, Weight ε (V i)) (p : 0 < ε) (b : ε ≤ 1)
    (pd : 0 < δ)
    (bound : ∀ η ∈ Ioc 0 (min ε δ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      variation r η V t ≤ C*(1+log (1/ε))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s : Y, ‖s‖ ≤ ε →
      translated r V t s ≤ chainCost C * (1+log (1/ε)) * ‖s‖ := by
  simpa only [chainCost,← mul_assoc] using translated_limit r h p b pd
    (G:=fun _ => C*(1+log (1/ε))) tendsto_const_nhds bound

theorem translated_flat (pd : 0 < δ)
    (bound : ∀ η ∈ Ioc 0 (min 1 δ), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      variation r η (fun _ _ => 1) t ≤ C) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ s : Y, ‖s‖ ≤ 1 →
      translated r (fun _ _ => 1) t s ≤ chainCost C * ‖s‖ :=
  translated_limit r (V:=fun _ _ => 1) (fun _ => Or.inr rfl) one_pos le_rfl pd
    (G:=fun _ => C) tendsto_const_nhds bound

def dyadicScale (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹

theorem translated_dyadic (v : ℕ → Fin 6 → ℝ → ℝ)
    (h : ∀ n i, Weight (dyadicScale n) (v n i))
    (bound : ∀ n, ∃ δ > (0:ℝ), ∀ η ∈ Ioc 0 (min (dyadicScale n) δ),
      ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        variation r η (v n) t ≤ C*(1+log (1/dyadicScale n))) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ n, ∀ s : Y, ‖s‖ ≤ dyadicScale n →
      translated r (v n) t s ≤ chainCost C * (1+log (1/dyadicScale n)) * ‖s‖ := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨δ,p,b⟩ := bound n
  exact translated_bound r (h n) (by unfold dyadicScale; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) p b

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
