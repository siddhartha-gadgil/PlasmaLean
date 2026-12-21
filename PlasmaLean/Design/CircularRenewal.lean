/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPassage

/-! # Coupled thermal baths with staggered replacement -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Renewal

open Filter
open scoped Topology

/-- Kinetic energy at launch E, signed energy from the bath B, survivor
energy in this cell D and fraction a returned locally at replacement. -/
def debit (E B D a : ℝ) := E+B-a*D

theorem conservation {E F B G D R W : ℝ}
    (cycle : D+R+W = E+F+B+G) (a b : ℝ) :
    debit E B D a + debit F G R b = W+(1-a)*D+(1-b)*R := by
  unfold debit
  linarith

/-- The signed sum of crossing energies telescopes even for repeated returns.
Each event contributes the energy lost from the cell at that crossing. -/
theorem signed_sum {n : ℕ} (jump exchange stock : ℕ → ℝ)
    (step : ∀ i < n, stock (i+1) = stock i + exchange i - jump i) :
    ∑ i ∈ Finset.range n, jump i =
      stock 0 + (∑ i ∈ Finset.range n, exchange i) - stock n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun i hi => step i (Nat.lt_succ_of_lt hi))]
    linarith [step n (Nat.lt_succ_self n)]

theorem debit_bound {E B D a δ : ℝ} (pos : 0 ≤ E) (lo : 0 ≤ a) (hi : a ≤ 1)
    (err : |B| + |D-E| ≤ δ) :
    |debit E B D a| ≤ (1-a)*E+δ := by
  have aux : |a*(D-E)| ≤ |D-E| := by
    rw [abs_mul, abs_of_nonneg lo]
    exact mul_le_of_le_one_left (abs_nonneg _) hi
  unfold debit
  rw [abs_le]
  have p := mul_nonneg (sub_nonneg.mpr hi) pos
  constructor <;> linarith only [p,err,(abs_le.mp aux).1,(abs_le.mp aux).2,
    le_abs_self B,neg_le_abs B]

/-- Base lifetime log s and physical inventory s⁴ times base inventory,
absorbed into the three energy totals. -/
def power (E B D a s : ℝ) := s^2 * debit E B D a / Real.log s

def Control (E : ℝ) (B D a : ℝ → ℝ) : Prop :=
  0 ≤ E ∧ ∃ C : ℝ, ∀ᶠ s : ℝ in atTop, 0 ≤ a s ∧ a s ≤ 1 ∧
    |B s| + |D s-E| ≤ C * (Real.log s ^ 4 / s)

theorem power_limit {E : ℝ} {B D a : ℝ → ℝ} (ctrl : Control E B D a) :
    Tendsto (fun s => power E (B s) (D s) (a s) s / s^2) atTop (𝓝 0) := by
  obtain ⟨pos,C,h⟩ := ctrl
  have t := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  simp only [one_mul,add_zero] at t
  have small := (t.const_mul C).eventually (gt_mem_nhds
    (show C*0 < 1 by simp))
  apply squeeze_zero_norm' (a := fun s => (E+1)/Real.log s)
  · filter_upwards [h,small,eventually_gt_atTop (1:ℝ)] with s hs sm big
    have ps : 0 < s := by linarith
    have bd := debit_bound pos hs.1 hs.2.1 hs.2.2
    rw [Real.norm_eq_abs, power, div_right_comm, mul_div_cancel_left₀ _ (by positivity : s^2 ≠ 0),
      abs_div,abs_of_pos (Real.log_pos big)]
    apply div_le_div_of_nonneg_right _ (Real.log_pos big).le
    linarith only [bd, sm, mul_nonneg hs.1 pos]
  · exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

open Heat Fusion DTPlasma

theorem with_renewal {sv N M d Q B G D R a b : ℝ → ℝ} {V W r S : ℝ}
    (pv : 0 < V) (pw : 0 < W) (pr : 0 < r) (small : r^2*W ≤ 1e-5*V)
    (area : 4*V ≤ S)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22)
    (dep : ∀ᶠ s in atTop, 0.9 ≤ d s ∧ d s ≤ 1)
    (tn : Tendsto (fun s => N s / s^2) atTop (𝓝 0))
    (tm : Tendsto (fun s => M s / s^2) atTop (𝓝 0))
    (tq : Tendsto (fun s => Q s / s^2) atTop (𝓝 0))
    {E F : ℝ} (cc : Control E B D a) (ce : Control F G R b) (U Z : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∃ X Y, ScaledSteady sv V W r S s U Z
      (N s + power E (B s) (D s) (a s) s)
      (M s + power F (G s) (R s) (b s) s) (d s) X Y ∧
      23*(X+Y+Q s) < (dilate (core V) s).fusionPower sv 10 := by
  apply Winding.with_windings pv pw pr small area lo hi dep _ _ tq U Z
  · simpa only [zero_add, add_div] using tn.add (power_limit cc)
  · simpa only [zero_add, add_div] using tm.add (power_limit ce)

end PlasmaLean.Circular.Renewal
