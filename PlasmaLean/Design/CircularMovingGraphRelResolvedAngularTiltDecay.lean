/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRemainder

/-! # Subexponential constants for all pointwise mixed jets -/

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

variable {y : ℕ → ℝ → ℝ → ℝ} {r : ℝ}

/-- Every mixed time/meridian derivative decays exponentially, with
subexponential dependence on the degree of the speed expansion. The
bound includes the two poles. -/
theorem Chain.decay (c : Chain y) (p : r ∈ Ioo (0:ℝ) 1) (j k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ z ∈ Icc (-1:ℝ) 1,
      r^n * |jet y j k n t z| ≤ C * exp (-t) := by
  obtain ⟨A,a,g⟩ := c.remainders p j k 0 (k+2) (by omega)
  obtain ⟨B,b,h⟩ := c.center p j k
  refine ⟨A+B,by positivity,?_⟩
  intro n t ht z hz
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => c.rescaled_z r j k n t z)
    ((c.rescaled_cont r j (k+1) n t).intervalIntegrable 0 z)
  have m := g n t ht z hz
  simp only [remainder,pow_zero,one_mul,Nat.add_zero,d] at m
  have l := (abs_sub_abs_le_abs_sub (rescaled y r j k n t z)
    (rescaled y r j k n t 0)).trans m
  have v : |rescaled y r j k n t z| ≤ A+B := by linarith [h n t ht]
  rw [rescaled,abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg p.1.le _) (exp_pos _).le)] at v
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_right_comm]
  exact v

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
