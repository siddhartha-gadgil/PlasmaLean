/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellEstimateMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Pulse scale and logarithmic loss bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

open Filter Topology


/-- Radius cutoff and matched timescale for angular diffusion. -/
theorem angular_scale {S L : ℝ} (ps : 1 ≤ S) (pl : 0 < L) :
    let R := S ^ ((1:ℝ)/5)
    let σ := S ^ ((4:ℝ)/5)/L
    1 ≤ R ∧ Real.sqrt S * Real.sqrt (R^3) = σ*L ∧ S/R = σ*L := by
  have s : 0 < S := by linarith
  dsimp only
  rw [div_mul_cancel₀ _ pl.ne']
  refine ⟨Real.one_le_rpow ps (by norm_num),?_,?_⟩
  · rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast s.le,← Real.rpow_mul s.le,← Real.rpow_add s]
    norm_num
  rw [show (4:ℝ)/5 = 1-1/5 by ring,Real.rpow_sub s,Real.rpow_one]

/-- Radius one and no high-speed contribution when all species use OU. -/
theorem ou_scale {S L : ℝ} (pl : 0 < L) :
    Real.sqrt S * Real.sqrt ((1:ℝ)^3) = S ^ ((1:ℝ)/2)/L*L := by
  rw [div_mul_cancel₀ _ pl.ne']
  simp [Real.sqrt_eq_rpow]

/-- Under the subcritical power-law duration the explicit mass and entropy
envelopes vanish, including the borderline logarithmic factors. -/
theorem cell_scale_decay {τ p κ : ℝ} (pt : 0 < τ) (dur : p*κ < 1) (n : ℕ) :
    Tendsto (fun L : ℝ => (3*Real.log L)^n * ((τ*L^p)^κ/L)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (sub_pos.mpr dur)).tendsto_div_nhds_zero
  have t := h.const_mul ((3:ℝ)^n * τ^κ)
  rw [mul_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_natCast,Real.rpow_sub hx,Real.rpow_one,
    Real.mul_rpow pt.le (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le]
  rw [div_div_eq_mul_div]
  ring

/-- Finite-size control of the floor and the hot flux remainder at a = 3 log L. -/
theorem cell_remainder {S L κ : ℝ} (ps : 1 ≤ S) (pl : 1 ≤ L)
    (pk : 0 ≤ κ) (bound : S ≤ L^3) :
    1/L^2 + S/L * Real.exp (-(3*Real.log L)) ≤ 2 * (S^κ/L) := by
  have p : 0 < L := by linarith
  rw [Real.exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log p]
  have u : 1/L^2 ≤ 1/L := by
    gcongr
    nlinarith
  have v : S/L * (L^3)⁻¹ ≤ 1/L := by
    field_simp
    exact bound
  linarith [div_le_div_of_nonneg_right (Real.one_le_rpow ps pk) p.le]

/-- The admissible large-device regime for either duration exponent. -/
theorem cell_regime {τ p κ K δ : ℝ}
    (pt : 0 < τ) (pp : 0 < p) (small : p < 3) (dur : p*κ < 1)
    (pd : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ 3*Real.log L ∧
      1 ≤ τ*L^p ∧ τ*L^p ≤ L^3 ∧ K*(3*Real.log L)*((τ*L^p)^κ/L) < δ := by
  have h := (cell_scale_decay pt dur 1).const_mul K
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1),(tendsto_rpow_atTop pp).eventually
    (eventually_ge_atTop (1/τ)),(tendsto_rpow_atTop (sub_pos.mpr small)).eventually
    (eventually_ge_atTop τ),h.eventually (gt_mem_nhds pd)] with L hL l a b c
  have z : 0 < L := by linarith
  refine ⟨hL,by linarith,(div_le_iff₀' pt).mp a,?_,?_⟩
  · rw [Real.rpow_sub z,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at b
    exact (le_div_iff₀ (Real.rpow_pos_of_pos z _)).mp b
  simpa only [pow_one,mul_assoc] using c

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
