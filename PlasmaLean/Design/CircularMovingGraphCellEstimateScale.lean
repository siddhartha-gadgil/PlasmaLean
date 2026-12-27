/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTagLedger
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! # Absorbing the currents for pressure cells and internal first exits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

variable {K C a α σ I H d Z m n M L R S T : ℝ}

/-- Uniform version of (23)–(25) including T6. Take T zero for OU,
or T = S/R for angular diffusion. Both choices use the same absorption
constant, independently of the pressure jump or empty cells. -/
theorem cell_current (ca : 1 ≤ C) (pk : 32*C^3 ≤ K)
    (pa : 1 ≤ a) (ps : 0 < σ) (width : α = K*a*σ)
    (pl : 0 < L) (pr : 1 ≤ R) (pd : 0 ≤ d) (ph : 0 ≤ H)
    (pi : 0 ≤ I)
    (scale : Real.sqrt S * Real.sqrt (R^3) ≤ σ*L) (tail : T ≤ σ*L)
    (curr : I ≤ C * Real.sqrt S / (α*L) * Real.sqrt (d*(α+R^3*H)) +
      C*T / (α*L) * (H+α)) :
    16*C^2*(a*I) ≤ d + H + α := by
  have pc : 0 < C := by linarith
  have pK : 0 < K := lt_of_lt_of_le (by positivity) pk
  have aa : 0 < a := by linarith
  have pp : 0 < α := by rw [width]; positivity
  have rr : 1 ≤ R^3 := one_le_pow₀ pr
  have u : Real.sqrt (d*(α+R^3*H)) ≤ Real.sqrt (R^3) * (d+H+α) := by
    have w : d*(α+R^3*H) ≤ R^3*(d+H+α)^2 := by
      calc
        _ ≤ d*(R^3*α+R^3*H) := by
          gcongr
          exact le_mul_of_one_le_left pp.le rr
        _ = R^3*(d*(α+H)) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith [sq_nonneg (d-(α+H))]
    apply (Real.sqrt_le_sqrt w).trans
    rw [Real.sqrt_mul (by linarith),Real.sqrt_sq (by positivity)]
  have b : I*(α*L) ≤ 2*C*(σ*L)*(d+H+α) := by
    have e := mul_le_mul_of_nonneg_right curr (show 0 ≤ α*L by positivity)
    rw [add_mul,mul_right_comm (_ / _) _ (α*L),div_mul_cancel₀ _ (by positivity),
      mul_right_comm (_ / _) _ (α*L),div_mul_cancel₀ _ (by positivity)] at e
    apply e.trans
    calc
      _ ≤ C * Real.sqrt S * (Real.sqrt (R^3) * (d+H+α)) + C*(σ*L)*(H+α) := by gcongr
      _ = C*(Real.sqrt S * Real.sqrt (R^3))*(d+H+α)+C*(σ*L)*(H+α) := by ring
      _ ≤ C*(σ*L)*(d+H+α)+C*(σ*L)*(d+H+α) := by gcongr; linarith
      _ = _ := by ring
  rw [width] at b
  apply le_of_mul_le_mul_left _ (show 0 < 2*C*(σ*L) by positivity)
  rw [width]
  linarith only [b,mul_le_mul_of_nonneg_right pk (show 0 ≤ a*I*σ*L by positivity)]

/-- The wall number and the sum of absolute inventory changes have one
fewer logarithm than the normalized entropy, heat and dissipation. -/
theorem cell_budget (ca : 1 ≤ C) (pa : 1 ≤ a) (pp : 0 < α)
    (pe : σ ≤ a*α)
    (energy : Z ≤ C*(σ + a*(m+n)))
    (cutoff : m+n ≤ C*(α+I))
    (curr : 16*C^2*(a*I) ≤ Z + α) :
    Z ≤ 3*C^2*(a*α) ∧ I ≤ α ∧ m+n ≤ 2*C*α := by
  have pc : 0 < C := by linarith
  have aa : 0 < a := by linarith
  have cp : 1 ≤ C^2 := one_le_pow₀ ca
  have p : α ≤ C^2*(a*α) :=
    le_trans (le_mul_of_one_le_left pp.le pa) (le_mul_of_one_le_left (by positivity) cp)
  have e : Z ≤ 2*C^2*(a*α)+C^2*(a*I) := by
    calc
      _ ≤ C*(a*α+a*(C*(α+I))) := energy.trans (by gcongr)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ca (show 0 ≤ C*a*α by positivity)]
  have b : I ≤ α := by
    apply le_of_mul_le_mul_left _ (show 0 < 15*C^2*a by positivity)
    linarith only [e,curr,p,show 0 ≤ C^2*(a*α) by positivity]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ C^2*a by positivity)],
    b,by linarith [mul_le_mul_of_nonneg_left b pc.le]⟩

/-- T9 with the reference change retained. F is the initial minus final
unlabelled free energy, measured against the global reference. -/
theorem cell_tag_action {E E₀ N N₀ A W B F : ℝ}
    (ca : 1 ≤ C) (pa : 1 ≤ a) (pp : 0 < α) (pm : 0 ≤ M)
    (ledger : E + d + (W + tagBase*m) ≤ E₀ + tagBase*N₀ + B + tagRate*M)
    (terminal : E₀ - F + tagBase*N - tagRate*(A+M) ≤ E)
    (mass : N + m = N₀) (wall : -a*m + (1-Real.exp (-a))*B ≤ W)
    (tail : Real.exp (-a)*B ≤ C^2*(a*α))
    (change : F ≤ C^2*(a*α)) (lost : m ≤ 2*C*α) (strip : A ≤ 2*C*α) :
    d ≤ 6*C^2*(a*α) + M := by
  have pc : 0 < C := by linarith
  have aa : 0 < a := by linarith
  have q : 2*tagRate ≤ 1 := by
    unfold tagRate
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have b := mul_le_mul_of_nonneg_right ca (show 0 ≤ C*a*α by positivity)
  have l : a*m ≤ 2*C^2*(a*α) := by linarith [mul_le_mul_of_nonneg_left lost aa.le]
  have s : tagRate*A ≤ 2*C^2*(a*α) := by
    have u := mul_le_mul_of_nonneg_left strip tagRate_nonneg
    have v := mul_le_mul_of_nonneg_right q (show 0 ≤ C*α by positivity)
    linarith [show 0 ≤ C*α by positivity,mul_le_mul_of_nonneg_right pa (show 0 ≤ C*α by positivity)]
  rw [← mass] at ledger
  linarith only [ledger,terminal,wall,l,s,tail,change,mul_le_mul_of_nonneg_right q pm]

/-- Absorb the selected strip cost as well. Here I is the current computed
with the auxiliary densities, M counts first exits even if particles return. -/
theorem cell_tag_budget (ca : 1 ≤ C) (pa : 1 ≤ a) (pp : 0 < α)
    (pi : 0 ≤ I)
    (action : d ≤ 6*C^2*(a*α) + M)
    (entropyBound : H ≤ 3*C^2*(a*α))
    (curr : 16*C^2*(a*I) ≤ d + H + α)
    (cutoff : M ≤ C*(α+I)) :
    I ≤ α ∧ M ≤ 2*C*α ∧ d ≤ 8*C^2*(a*α) := by
  have pc : 0 < C := by linarith
  have aa : 0 < a := by linarith
  have dom (x : ℝ) (px : 0 ≤ x) : C*x ≤ C^2*(a*x) := by
    calc
      _ ≤ C*(C*(a*x)) := by
        apply mul_le_mul_of_nonneg_left _ pc.le
        exact (le_mul_of_one_le_left px pa).trans (le_mul_of_one_le_left (by positivity) ca)
      _ = _ := by ring
  have b : I ≤ α := by
    apply le_of_mul_le_mul_left _ (show 0 < 15*C^2*a by positivity)
    linarith only [curr,action,entropyBound,cutoff,dom I pi,dom α pp.le,
      mul_le_mul_of_nonneg_right ca pp.le,pp]
  have c : M ≤ 2*C*α := by linarith [mul_le_mul_of_nonneg_left b pc.le]
  exact ⟨b,c,by linarith [dom α pp.le]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
