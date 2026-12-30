/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltScaledData
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonic

/-! # A rational envelope for the tilted velocity profile -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

namespace Lap

variable {L α ρ ξ x : ℝ}

def scale (L : ℝ) := 4^4 * (L+1) * (1 + L*(L+1))^2

def roof (L α ρ ξ : ℝ) :=
  let s := Real.sqrt (α * max ξ 0 + ρ^3)
  scale L * α / (s * (1+s)^2)

theorem fourth (u : ℝ) (p : 0 ≤ u) : (1 + u)^4 * Real.exp (-u) ≤ 4^4 := by
  have g : 1 + u ≤ 4 * Real.exp (u/4) := by linarith [Real.add_one_le_exp (u/4)]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply (pow_le_pow_left₀ (by positivity) g 4).trans
  rw [mul_pow,← Real.exp_natCast_mul]
  norm_num
  linarith

theorem square_control (p : 0 < ρ) (a : 0 ≤ α) (u : ρ ≤ x) (j : x ≤ L) (q : 0 ≤ ξ) :
    Real.sqrt (α*ξ + ρ^3) ≤ x*(L+1)*(1+α/x^3*ξ) := by
  have r := p.trans_le u
  have l := r.trans_le j
  let z := 1+α/x^3*ξ
  have k : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have e : 0 < z := one_pos.trans_le k
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ α*ξ + x^3 := by gcongr
    _ = x^2 * x * z := by unfold z; field_simp; ring
    _ ≤ x^2 * (L+1)^2 * z^2 := by
      gcongr <;> nlinarith
    _ = _ := by unfold z; ring

theorem majorize (p : 0 < ρ) (a : 0 ≤ α) (u : ρ ≤ x) (j : x ≤ L) (q : 0 ≤ ξ) :
    let ν := α/x^3
    x^2 * ν * (1+ν*ξ) * Real.exp (-(ν*ξ)) ≤ roof L α ρ ξ := by
  intro ν
  let s := Real.sqrt (α*ξ + ρ^3)
  have r := p.trans_le u
  have l := r.trans_le j
  have n : 0 ≤ ν := by unfold ν; positivity
  have h : 0 < s := by unfold s; positivity
  have b : s ≤ x*(L+1)*(1+ν*ξ) := square_control p a u j q
  have c : 1+s ≤ (1 + L*(L+1)) * (1+ν*ξ) := by
    nlinarith only [b,mul_le_mul_of_nonneg_right j
      (by positivity : 0 ≤ (L+1)*(1+ν*ξ)),mul_nonneg n q]
  unfold roof
  rw [max_eq_left q,le_div_iff₀ (by positivity)]
  calc
    _ ≤ x^2 * ν * (1+ν*ξ) * Real.exp (-(ν*ξ)) *
        (x*(L+1)*(1+ν*ξ) * ((1+L*(L+1))*(1+ν*ξ))^2) := by gcongr
    _ = (1+ν*ξ)^4 * Real.exp (-(ν*ξ)) * (L+1) * (1+L*(L+1))^2 * α := by
      have w : x^3 * ν = α := by unfold ν; field_simp
      rw [← w]
      ring
    _ ≤ _ := by
      unfold scale
      gcongr
      exact fourth _ (by positivity)

end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
