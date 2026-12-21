/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Kernel.Fusion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Equal pressure and thermal power margins in the two-volume model -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Heat

open Fusion DTPlasma

def core (V : ℝ) : DTPlasma := ⟨1e20,V,1,0.32,1⟩

/-- Nonreacting hydrogen. Only the radiation and thermal energy laws are used. -/
def edge (W : ℝ) : DTPlasma := ⟨1e22,W,1,0,1⟩

def pressure (p : DTPlasma) (T : ℝ) := p.n * (1+p.ionRatio) * T * keV

theorem equal_pressure (V W : ℝ) :
    pressure (core V) 10 = pressure (edge W) 0.1 ∧ 0 < pressure (core V) 10 := by
  norm_num [pressure,core,edge,keV]

variable {V W : ℝ} {sv : ℝ → ℝ}

theorem core_physical (pv : 0 < V) : PhysicalPlasma (core V) := by
  refine ⟨by norm_num [core],pv,by norm_num [core],1,fun _ => 1,fun _ => 0.68,?_⟩
  norm_num [core]

theorem power_margins (pv : 0 < V)
    (lo : 1.124e-22 ≤ sv 10) (hi : sv 10 ≤ 1.148e-22) :
    let R := (core V).bremsPower 10
    let A := 0.9 * (core V).alphaPower sv 10
    let P := (core V).fusionPower sv 10
    0 < R ∧ R < 17000*V ∧ 0.858*R < A ∧ A < 0.877*R ∧ 4.79*R < P ∧ P < 4.90*R := by
  have a : 3.1622 ≤ Real.sqrt 10 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 10 ≤ 3.1623 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have av := mul_le_mul_of_nonneg_right a pv.le
  have bv := mul_le_mul_of_nonneg_right b pv.le
  have lv := mul_le_mul_of_nonneg_right lo pv.le
  have hv := mul_le_mul_of_nonneg_right hi pv.le
  norm_num [bremsPower,alphaPower,fusionPower,bremsCoeff,alphaEnergy,fusionEnergy,keV,core]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [av,bv,lv,hv,pv]

theorem radiation (pw : 0 < W) (small : W ≤ 1e-5 * V) :
    0 < (edge W).bremsPower 0.1 ∧ (edge W).bremsPower 0.1 ≤ 0.01*(core V).bremsPower 10 := by
  have e : Real.sqrt 0.1 = Real.sqrt 10 / 10 := by
    rw [show (0.1:ℝ) = 10 / 10^2 by norm_num,Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  constructor
  · unfold bremsPower bremsCoeff edge
    dsimp
    positivity
  · unfold bremsPower
    rw [e]
    norm_num [bremsCoeff,core,edge]
    linarith only [mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg 10)]

end PlasmaLean.Circular.Heat
