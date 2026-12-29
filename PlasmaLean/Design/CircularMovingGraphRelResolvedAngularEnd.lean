/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPrepare

/-! # Removal of the positive time shift and approximation of the true slope -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)


theorem remove_shift {F X Y H ψ : Phase → ℝ} {t K η : ℝ} (p : 0 < t)
    (a : Bound (F-(X+t • ψ)) (2*(t*η)+4*t*((2*K+4)*η)))
    (b : Bound (X-Y) (t*η)) (c : Bound (H-ψ) η) :
    Bound (t⁻¹ • (F-Y) - H) ((8*K+20)*η) := by
  have d := ((a.add b).smul t⁻¹).sub c
  have u : t⁻¹ • (F - (X + t • ψ) + (X - Y)) - (H - ψ) = t⁻¹ • (F-Y) - H := by
    simp only [smul_add,smul_sub,inv_smul_smul₀ p.ne']
    abel
  rw [u,abs_of_pos (inv_pos.mpr p)] at d
  exact d.mono (le_of_eq (by field_simp; ring))

theorem remove_start {x₀ : Total} {f : ℝ → Total} {F G : Phase → ℝ}
    {X : ℝ → Phase → ℝ} {ε t η : ℝ}
    (p : 0 < ε) (a : f 0 = x₀) (b : ⇑x₀ =ᵐ[ν] F) (c : Bound (X ε - F) (t*η)) :
    size (discrepancy f (testShift X G ε) 0) ≤ t*η := by
  rw [discrepancy,shift_eval _ _ p (by simp),a,zero_add,zero_smul,add_zero]
  exact (c.swap.congr (b.symm.sub EventuallyEq.rfl)).le

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
