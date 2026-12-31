/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastShifted

/-! # Full-space estimate against an isotropic evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open MaxwellGroup Discrepancy.Comparison
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {ν₀ : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (ν₀ i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
    {φ χ : Weight}

def factor₂ (K T : ℝ) := Real.sqrt (11 * Real.exp ((2*K+1)*T))

variable {K L η s t : ℝ}

theorem estimate (r : Pulse a h m pm κ p D δ R x₀ u₀ u f)
    (g : RadialTrial χ) (pd : 0 < δ)
    (k : Cost G q T ρ M N P L K) (l : 0 ≤ K) (y : 0 ≤ η)
    (z : ∀ t ∈ Icc 0 T, Truncated L (f t))
    (j : ∀ t ∈ Icc 0 T, Truncated L (g.test.density t))
    (err : ∀ t ∈ Ioo 0 T, Bound (collision a t (g.test.density t) - timeSlope χ t) η)
    (w : ∀ t ∈ Ioo 0 T, Cheap h δ η (drag χ m q (E κ p u) (B κ p D u) t))
    (a₀ : 0 ≤ s) (b : s ≤ t) (c : t ≤ T)
    (init : Bound (discrepancy f χ s) (3*η)) :
    Bound (discrepancy f χ t) (η * factor₂ K T) := by
  obtain ⟨m₀,m₁,_⟩ := distance_variation r pd g.smooth g.compact
  have v := shifted_growth l m₁ (fun t ht =>
    control r g k ht (z t (Ioo_subset_Icc_self ht)) (j t (Ioo_subset_Icc_self ht))
      (err t ht) (w t ht)) a₀ b c
  refine ⟨m₀ _ ⟨a₀.trans b,c⟩,le_of_sq_le_sq (v.trans ?_) (by unfold factor₂; positivity)⟩
  rw [factor₂,mul_pow,Real.sq_sqrt (by positivity)]
  have t := pow_le_pow_left₀ (size_nonneg _) init.le 2
  linarith only [mul_le_mul_of_nonneg_right t (Real.exp_pos ((2*K+1)*T)).le]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
