/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPartial

/-! # Geometric domination of the speed derivative -/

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

open Real
variable {y : ℕ → ℝ → ℝ → ℝ} {r R : ℝ}

def major (r R : ℝ) (i : ℕ) : ℝ :=
  (1 + (i:ℝ)/r) * (r/R)^i

theorem major_summable (p : 0 < r) (l : r < R) : Summable (major r R) := by
  have q := p.trans l
  have e := div_pos p q
  have m := (div_lt_one q).mpr l
  have a := summable_geometric_of_lt_one e.le m
  have b := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r/R‖ < 1 by rw [norm_of_nonneg e.le]; exact m)
  convert a.add (b.mul_left (r⁻¹)) using 1
  funext i
  simp only [major,pow_one,div_eq_mul_inv]
  ring

theorem major_estimate (p : 0 < r) (l : r < R) {v : ℝ} (u : v ∈ Icc (0:ℝ) r) (i : ℕ) :
    |v^i| ≤ major r R i * R^i ∧
    |(i:ℝ)*v^(i-1)| ≤ major r R i * R^i := by
  have pv := u.1
  have q := p.trans l
  have e : major r R i * R^i = (1+(i:ℝ)/r)*r^i := by
    unfold major
    rw [mul_assoc,← mul_pow,div_mul_cancel₀ _ q.ne']
  rw [e,abs_of_nonneg (by positivity : 0 ≤ v^i),abs_of_nonneg (by positivity)]
  have m : 0 ≤ (i:ℝ)/r := by positivity
  constructor
  · exact (pow_le_pow_left₀ pv u.2 i).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right m))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pv u.2 (i-1)) (by positivity :
    0 ≤ (i:ℝ))).trans ?_
  cases i with
  | zero => norm_num
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ r,add_mul]
    have a : ((i+1:ℕ):ℝ)/r * (r^i*r) = ((i+1:ℕ):ℝ)*r^i := by field_simp
    rw [a]
    exact le_add_of_nonneg_left (by positivity)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
