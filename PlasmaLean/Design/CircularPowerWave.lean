/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareExistence

/-! # The factorial-normalized multilinear expansion of a Fourier character -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open ContinuousMultilinearMap

def waveJet (k : Mode) (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Angles) ℂ :=
  (n.factorial:ℂ)⁻¹ • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (fun _ => phaseK k)

theorem waveJet_norm (k : Mode) (n : ℕ) : ‖waveJet k n‖ ≤ lengthK k ^ n / (n.factorial:ℝ) := by
  rw [waveJet, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).norm_compContinuousLinearMap_le (E := fun _ => Angles) (fun _ => phaseK k)).trans ?_
  simp only [norm_mkPiAlgebra, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (phaseK_bound k) n

theorem waveJet_diag (k : Mode) (n : ℕ) (v : Angles) :
    waveJet k n (fun _ => v) = (phaseK k v)^n / (n.factorial:ℂ) := by
  simp [waveJet, div_eq_inv_mul]

theorem waveJet_sum (k : Mode) (v : Angles) :
    HasSum (fun n => waveJet k n (fun _ => v)) (wave k v) := by
  simp only [waveJet_diag, wave, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

end PlasmaLean.Circular.CoilControl.Newton
