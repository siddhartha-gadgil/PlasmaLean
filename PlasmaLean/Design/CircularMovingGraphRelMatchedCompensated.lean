/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRelative

/-! # A positive realization of balanced particle moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched


namespace Moments

variable (k : Moments) {P R η q l : ℝ} {S : Space →ₗ[ℝ] Space} {J : Space}

/-- Bounds in the full support ball, allowing all three populations.
Divisions in these coefficients never use the prescribed pressure,
which may vanish. -/
theorem compensated (p : 0 ≤ P) (e : η ≤ 1/2) (hs : 16*k.total*R^2*η ≤ k.Q)
    (b : ∀ X, |⟪S X,X⟫| ≤ η * P * ‖X‖^2)
    (hq : 0 < q) (hl : 0 < l)
    (j : 8*R*(2*k.AE+k.AD)*k.total*(l*‖J‖) ≤ P*q*k.determinant)
    {u : Space} (s : ‖u‖ ≤ R) :
    let N := k.count l (P + thirdTrace S)
    let f := fun a => shape N a (k.adjust weights l) (axes S) u
    0 ≤ N ∧ f (k.deuteron q l J) ∈ Icc (N/2) (3*N/2) ∧
      f (k.electron q l J) ∈ Icc (N/2) (3*N/2) ∧ f 0 ∈ Icc (N/2) (3*N/2) := by
  intro N f
  have w := k.allows_of_relative p e hq j b
  obtain ⟨a,d⟩ := k.dipoles hq hl w s
  have z := k.quadratic weights (axes S) hl (k.small_of_relative p e hs b) s
  have n := k.count_nonneg ((div_nonneg p zero_le_two).trans (positive_pressure p e b)) l
  rw [abs_le] at a d z
  refine ⟨n,?_⟩
  simp only [f,N,shape,mem_Icc,inner_zero_left]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

end Moments

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
