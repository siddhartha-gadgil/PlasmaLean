/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelBounds
public import PlasmaLean.Design.CircularMovingGraphRelKernelWeights
public import PlasmaLean.Design.CircularMovingGraphRelKernelSmooth

/-! # One integer certificate for a relativistic reaction panel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Bosch (Box Ratio)

/-- The widened interval lies entirely inside the plateau. -/
def plateau (i : ℕ) : Bool := Nat.ble (9*scale) (lo i) && Nat.ble (hi i) (81*scale)

/-- The widened interval misses the closed relative gate. The strict inequalities
match the endpoint choices in the laboratory comparison. -/
def miss (i : ℕ) : Bool := Nat.ble (hi i+1) 2848000 || Nat.ble 25952001 (lo i)

/-- Integer panel test. The original six fields encode two Gamow arguments in
millionths, two accepted step heights and two Gaussian densities in units of 10⁻¹⁰.
The step heights include the flux factors. -/
def check (i : ℕ) (p : Box) : Bool :=
  Nat.ble 1 (den (hi i) (lo i)) && Nat.ble 1 (den (lo i) (hi i)) &&
  expOk i p.a p.b &&
  (Nat.ble p.l 0 || (plateau i && (Ratio.power (Bosch.digit p.l) 2).le (kernelLo i p.b))) &&
  (miss i || (kernelHi i p.a).le (Ratio.power (Bosch.digit p.u) 2)) &&
  Nat.ble p.u 168999999999 &&
  (Ratio.power (Bosch.digit p.w) 2).le (weightLo i) &&
  (weightHi i).le (Ratio.power (Bosch.digit p.z) 2)

variable {i : ℕ} {p : Box}

/-- The integer plateau test authorizes the analytic lower sample. -/
theorem plateau_sound (h : plateau i = true) : 9 ≤ left i ∧ right i ≤ 81 := by
  simp only [plateau,Bool.and_eq_true] at h
  have a : 9*(scale:ℝ) ≤ lo i := by exact_mod_cast Nat.le_of_ble_eq_true h.1
  have b : (hi i:ℝ) ≤ 81*(scale:ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h.2
  rw [← (endpoints i).1,← (endpoints i).2,endpoint,endpoint]
  exact ⟨(le_div_iff₀ (by norm_num [scale])).mpr a,(div_le_iff₀ (by norm_num [scale])).mpr b⟩

/-- The integer exclusion test forces the upper comparison step to zero. -/
theorem miss_sound (h : miss i = true) : upper i = 0 := by
  simp only [miss,Bool.or_eq_true] at h
  apply ite_eq_right
  intro e
  rw [← (endpoints i).1,← (endpoints i).2,endpoint,endpoint,scale] at e
  push_cast at e
  rcases h with x | y
  · have a : (hi i:ℝ)+1 ≤ 2848000 := by exact_mod_cast Nat.le_of_ble_eq_true x
    linarith only [a,e.1]
  · have a : (25952001:ℝ) ≤ lo i := by exact_mod_cast Nat.le_of_ble_eq_true y
    linarith only [a,e.2]

/-- A passing panel gives bounds on both exact steps and the gamma density
simultaneously, uniformly in the calibration interval. -/
theorem check_sound (g : i ∈ grid) (ok : check i p = true) :
    Bosch.out p.l ≤ lower i ∧ upper i ≤ Bosch.out p.u ∧ Bosch.out p.u ≤ 16.9 ∧
    ∀ θ ∈ Icc (15:ℝ) 15.01, ∀ E ∈ Icc (node i) (right i),
      gammaWeight (E/θ)/θ ∈ Icc (Bosch.out p.w) (Bosch.out p.z) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨d1,d2⟩,e⟩,l⟩,u⟩,peak⟩,wl⟩,wu⟩ := ok
  refine ⟨?_,?_,?_,?_⟩
  · rcases l with zero | ⟨a,b⟩
    · have z := Nat.eq_zero_of_le_zero (Nat.le_of_ble_eq_true zero)
      rw [z,Bosch.out_eq,Nat.cast_zero,zero_div]
      exact (panel_order g).1
    · rw [lower,ite_eq_left (plateau_sound a)]
      exact kernelLo_sound g (Nat.le_of_ble_eq_true d1) e b
  · rcases u with zero | b
    · rw [miss_sound zero]
      exact Bosch.out_nn _
    · have t := kernelHi_sound g (Nat.le_of_ble_eq_true d2) e b
      unfold upper
      split
      · exact t
      · exact Bosch.out_nn _
  · have r : (p.u:ℝ) ≤ 168999999999 := by exact_mod_cast Nat.le_of_ble_eq_true peak
    rw [Bosch.out_eq]
    linarith only [r]
  · intro θ hθ E he
    have b := weight_sq g hθ he
    have pt : 0 < θ := by linarith only [hθ.1]
    exact ⟨Bosch.out_le wl (weightLo_pos _) (by unfold gammaWeight; positivity) b.1,
      Bosch.le_out wu (weightHi_pos _) b.2⟩

/-- Retaining one integer tick below the displayed threshold bounds the supremum
strictly, even after taking a supremum over all relative energies. -/
theorem check_peak {j : ℕ} {p : Box} (g : j ∈ grid) (ok : check j p = true) :
    upper j ≤ 16.8999999999 := by
  have b := (check_sound g ok).2.1
  simp only [check,Bool.and_eq_true] at ok
  have r : (p.u:ℝ) ≤ 168999999999 := by exact_mod_cast Nat.le_of_ble_eq_true ok.1.1.2
  rw [Bosch.out_eq] at b
  linarith only [r,b]

/-- A complete family of passing panels implies all pointwise physical hypotheses
on the accepted kernel needed by the depletion system. -/
theorem checked_kernel {boxes : ℕ → Box} (ok : ∀ j ∈ grid, check j (boxes j) = true)
    {θ c : ℝ} (hc : c ∈ Icc 52000 52002) (ht : 0 < θ) :
    Measurable (kernel c θ) ∧ ∀ z, kernel c θ z ∈ Icc (0:ℝ) 16.9 := by
  refine ⟨kernel_measurable c θ,kernel_bound hc ht ?_⟩
  intro j hj
  obtain ⟨_,u,b,_⟩ := check_sound hj (ok j hj)
  exact u.trans b

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
