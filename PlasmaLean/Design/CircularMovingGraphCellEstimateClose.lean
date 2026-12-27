/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCellEstimatePulse

/-! # Joint estimates for pressure cells and selected populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open MeasureTheory Set

/-- Two cutoff tests suffice to bound the inventory change even in a cell
meeting the vessel wall. The upper test can lose mass through the wall. -/
theorem cell_cutoffs {N N₀ high last low first loss e j : ℝ}
    (above : N ≤ high) (below : low ≤ N)
    (initUpper : last ≤ N₀ + e) (initLower : N₀ ≤ first + e)
    (lost : 0 ≤ loss) (outflow : high - last + loss ≤ j)
    (inner : first - low ≤ j) : |N-N₀| ≤ e+j := by
  rw [abs_le]
  constructor <;> linarith

/-- Finite sums of the signed reference corrections are controlled by the
sum of absolute inventory errors. Here i ranges over species-cell pairs. -/
theorem cell_sum {ι : Type*} (s : Finset ι) (ℓ N N₀ : ι → ℝ) {A : ℝ}
    (h : ∀ i ∈ s, |ℓ i| ≤ A) :
    |∑ i ∈ s, ℓ i * (N i-N₀ i)| ≤ A * ∑ i ∈ s, |N i-N₀ i| := by
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

/-- One prefix of (21). The global wall entropy and its vacuum flux cancel
before the local-reference correction is estimated. -/
theorem cell_prefix {loc loc₀ F F₀ d k H ref hot m a A N correction : ℝ}
    (balance : F + d + H ≤ F₀ + ref)
    (change : loc - loc₀ = F - F₀ - correction)
    (price : |correction| ≤ A*N)
    (dualWall : k - a*m + ref - Real.exp (-a)*hot ≤ H) :
    loc + d + k ≤ loc₀ + Real.exp (-a)*hot + a*m + A*N := by
  linarith [(abs_le.mp price).1]

/-- Strip estimate shared by (20) and T6 before absorbing the actions.
Powers of R only enter the two scalar scale comparisons. -/
def stripExpression (C S α L R T H d : ℝ) :=
  C * Real.sqrt S / (α*L) * Real.sqrt (d*(α+R^3*H)) +
      C*T / (α*L) * (H+α)

/-- Joint finite-device bound from the pressure-cell balances and the
binary entropy ledger. Z includes H and d. The constants are independent
of the velocity cutoff, mesh and mode space. M counts internal first exits.
Use angular_scale with T = S/R or ou_scale with R = 1 and T = 0. -/
theorem cell_close {S L R T C a σ K α I I₂ H d Z m n M d₂ : ℝ}
    {E E₀ N N₀ A W B F : ℝ}
    (ca : 1 ≤ C) (pk : 32*C^3 ≤ K)
    (pa : 1 ≤ a) (ps : 0 < σ) (width : α = K*a*σ)
    (pl : 0 < L) (pr : 1 ≤ R)
    (scale : Real.sqrt S * Real.sqrt (R^3) ≤ σ*L) (tail : T ≤ σ*L)
    (pd : 0 ≤ d) (ph : 0 ≤ H) (pi : 0 ≤ I)
    (pn : 0 ≤ n) (pm : 0 ≤ M) (pd₂ : 0 ≤ d₂) (pi₂ : 0 ≤ I₂)
    (parts : d+H ≤ Z)
    (energy : Z ≤ C*(σ + a*(m+n)))
    (cutoff : m+n ≤ C*(α+I))
    (curr : I ≤ stripExpression C S α L R T H d)
    (ledger : E + d₂ + (W + tagBase*m) ≤ E₀ + tagBase*N₀ + B + tagRate*M)
    (terminal : E₀ - F + tagBase*N - tagRate*(A+M) ≤ E)
    (mass : N + m = N₀) (wall : -a*m + (1-Real.exp (-a))*B ≤ W)
    (vacuum : Real.exp (-a)*B ≤ C^2*(a*α))
    (change : F ≤ C^2*(a*α)) (strip : A ≤ C*(α+I))
    (selected : I₂ ≤ stripExpression C S α L R T H d₂)
    (hit : M ≤ C*(α+I₂)) :
    Z ≤ 3*C^2*K*(a^2*σ) ∧ m+n ≤ 2*C*K*(a*σ) ∧
    M ≤ 2*C*K*(a*σ) ∧ d₂ ≤ 8*C^2*K*(a^2*σ) := by
  have pc : 0 < C := by linarith
  have aa : 0 < a := by linarith
  have one : 1 ≤ K := by linarith [one_le_pow₀ ca (n := 3)]
  have pp : 0 < α := by
    rw [width]
    have : 0 < K := by linarith
    positivity
  have pe : σ ≤ a*α := by
    rw [width]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) pa)
    exact le_mul_of_one_le_left ps.le (one_le_mul_of_one_le_of_one_le one pa)
  have j := cell_current ca pk pa ps width pl pr pd ph pi scale tail curr
  obtain ⟨b,i,v⟩ := cell_budget ca pa pp pe energy cutoff
    (j.trans (add_le_add_left parts α))
  have t := cell_tag_action ca pa pp pm ledger terminal mass wall vacuum change
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left i pc.le])
  have q := cell_current ca pk pa ps width pl pr pd₂ ph pi₂ scale tail selected
  obtain ⟨_,r,s⟩ := cell_tag_budget ca pa pp pi₂ t (by linarith) q hit
  rw [width] at b v r s
  exact ⟨by linarith only [b],by linarith only [v],by linarith only [r],by linarith only [s]⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
