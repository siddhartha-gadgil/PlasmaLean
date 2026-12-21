/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSlitSelection

/-! # Complexification of real multilinear forms in the two angular directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open ContinuousMultilinearMap

def jetAxis : Bool → ℝ × ℝ
  | true => (1,0)
  | false => (0,1)

def jetProj : Bool → Angles →L[ℂ] ℂ
  | true => ContinuousLinearMap.fst ℂ ℂ ℂ
  | false => ContinuousLinearMap.snd ℂ ℂ ℂ

variable {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)

def liftJet : ContinuousMultilinearMap ℂ (fun _ : Fin n => Angles) ℂ :=
  ∑ r : Fin n → Bool, (p (fun i => jetAxis (r i)) : ℂ) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun i => jetProj (r i))

theorem liftJet_norm : ‖liftJet p‖ ≤ 2^n * ‖p‖ := by
  have axis (b : Bool) : ‖jetAxis b‖ = 1 := by cases b <;> simp [jetAxis,Prod.norm_def]
  have proj (b : Bool) : ‖jetProj b‖ ≤ 1 := by
    cases b
    · exact ContinuousLinearMap.norm_snd_le _ _ _
    · exact ContinuousLinearMap.norm_fst_le _ _ _
  unfold liftJet
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin n → Bool => ‖p‖) ?_).trans_eq ?_)
  · intro r _
    have hp := p.le_opNorm (fun i => jetAxis (r i))
    simp only [axis, Finset.prod_const_one, mul_one] at hp
    rw [norm_smul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).norm_compContinuousLinearMap_le
      (E := fun _ => Angles) (fun i => jetProj (r i))).trans ?_
    rw [norm_mkPiAlgebra,one_mul]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => proj (r i))
  · simp

theorem liftJet_diag (v : ℝ × ℝ) :
    liftJet p (fun _ => embedPoint v) = (p (fun _ => v) : ℂ) := by
  let c (b : Bool) : ℝ := if b then v.1 else v.2
  have split : ∑ b, c b • jetAxis b = v := by
    simp [c, jetAxis]
  have proj (b : Bool) : jetProj b (embedPoint v) = (c b : ℂ) := by cases b <;> rfl
  have eq := p.map_sum (α := fun _ => Bool) (fun _ b => c b • jetAxis b)
  simp only [split] at eq
  rw [liftJet, _root_.sum_apply, eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [p.map_smul_univ (fun i => c (r i)) (fun i => jetAxis (r i))]
  simp only [_root_.smul_apply, compContinuousLinearMap_apply,
    mkPiAlgebra_apply, proj, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_prod]
  exact mul_comm _ _

end PlasmaLean.Circular.CoilControl.Newton
