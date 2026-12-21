/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationPair

/-! # Cancellation of the small divisor scale in the two correction equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def normalCost (K : ℝ) := 96 + (1 + K*96)*K

def tangentCost (K : ℝ) := 1 + K * normalCost K

theorem scales {γ e K m σ : ℝ} (pg : 0 < γ) (pe : 0 ≤ e) (pk : 0 < K)
    (hm : γ/K ≤ m) (p : 0 < σ) (u : σ ≤ 1) :
    let A := γ*e
    let M := γ*K
    let V := 48*(2*A/γ)/σ^2
    let N := V + (A + M*V)/m
    let F := A + M*N
    N ≤ normalCost K * e / σ^2 ∧ F/γ ≤ tangentCost K * e / σ^2 := by
  intro A M V N F
  have pm : 0 < m := lt_of_lt_of_le (by positivity) hm
  have pad : e ≤ e/σ^2 := (le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right pe (pow_le_one₀ p.le u))
  have v : V = 96 * (e/σ^2) := by unfold V A; field_simp; ring
  have n : N ≤ normalCost K * e / σ^2 := by
    unfold N
    rw [v]
    calc
      _ ≤ 96 * (e/σ^2) + (γ*(e/σ^2) + γ*K*(96 * (e/σ^2))) / (γ/K) := by
        unfold A M
        gcongr
      _ = _ := by unfold normalCost; field_simp
  refine ⟨n,?_⟩
  calc
    F/γ = e + K*N := by unfold F A M; field_simp
    _ ≤ e/σ^2 + K*(normalCost K * e / σ^2) := by gcongr
    _ = _ := by unfold tangentCost; ring

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
