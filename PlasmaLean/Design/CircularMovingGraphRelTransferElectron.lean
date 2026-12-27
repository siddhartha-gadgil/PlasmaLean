/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferEnergy
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)
namespace Window
variable (w : Window) (b : Calibrated) {e₀ : ℝ} (p : 0 < e₀)
  (θ : Activation 1) (C : Power)

def coefficient (e₀ : ℝ) (θ : Activation 1) (C : Power) (g : Cell → ℝ)
    (t : ℝ) (u : Cell) := θ.value t u * C.val t u / (w.eStar e₀ u * g u)

include b p in
theorem coefficient_reg (g : Cell → ℝ) (h : Reg (fun _ u => (g u)⁻¹)) :
    Reg (w.coefficient e₀ θ C g) := by
  have j := (((reg_activation θ).mul C.reg).mul (w.inverse_reg b p)).mul h
  unfold coefficient
  simpa only [div_eq_mul_inv,mul_inv,mul_assoc] using j

include p in
theorem coefficient_bounds (g : Cell → ℝ) {δ : ℝ} (d : 0 < δ) (l : ∀ u, δ ≤ g u)
    (t : ℝ) (u : Cell) :
    w.coefficient e₀ θ C g t u ∈ Icc 0 (C.max/(e₀*δ)) ∧
      w.coefficient e₀ θ C g t u * w.number 2 u ≤ C.max / δ := by
  have a : e₀ ≤ w.eStar e₀ u := le_max_right _ _
  have r := p.trans_le a
  have v := d.trans_le (l u)
  have j := θ.bound t u
  have k := C.bound t u
  have hi := (mul_le_of_le_one_left k.1 j.2).trans k.2
  have lo := mul_nonneg j.1 k.1
  have z : 0 ≤ w.coefficient e₀ θ C g t u := div_nonneg lo (mul_nonneg r.le v.le)
  refine ⟨⟨z,div_le_div₀ C.max.coe_nonneg hi (mul_pos p d) (mul_le_mul a (l u) d.le r.le)⟩,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (show w.number 2 u ≤ w.eStar e₀ u from
    le_max_left _ _) z) ?_
  rw [coefficient,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ r.ne']
  exact div_le_div₀ C.max.coe_nonneg hi d (l u)

end Window
namespace Window
variable (w : Window) (b : Calibrated) {e₀ lo : ℝ}
def controlled (p : 0 < e₀) (θ : Activation 1) (C : Power) (a : Block)
    (eq : ∀ u : Cell, a.count u = w.number 2 u) (g : Cell → ℝ)
    {δ : ℝ} (d : 0 < δ) (l : ∀ u, δ ≤ g u) (h : Reg (fun _ u => (g u)⁻¹))
    (b : Calibrated) : Rate a 1 where
  val := w.coefficient e₀ θ C g
  joint := (w.coefficient_reg b p θ C g h).joint
  L := (w.coefficient_reg b p θ C g h).lip.choose
  lip := (w.coefficient_reg b p θ C g h).lip.choose_spec
  max := ⟨C.max/(e₀*δ),by positivity⟩
  bound t u := (w.coefficient_bounds p θ C g d l t u).1
  J := C.max/δ
  jp := by positivity
  activated t u := by rw [eq]; exact (w.coefficient_bounds p θ C g d l t u).2

def coldRate (p : 0 < e₀) (θ : Activation 1) (C : Power) : Rate (w.cold b) 1 :=
  w.controlled p θ C _ (w.reset_count b.low 2 2) (fun u => w.mean b e₀ u - b.low.energy)
    zero_lt_one (fun u => by linarith [(w.bounds b (e₀:=e₀) u).1]) (w.cold_inv b p) b

def hotRate (p : 0 < e₀) (θ : Activation 1) (D : Power) : Rate (w.hot b) 1 :=
  w.controlled p θ D _ (w.reset_count b.high 2 2) (fun u => b.high.energy - w.mean b e₀ u)
    (by norm_num : (0:ℝ) < 0.3) (fun u => by linarith [(w.bounds b (e₀:=e₀) u).2])
      (w.hot_inv b p) b
