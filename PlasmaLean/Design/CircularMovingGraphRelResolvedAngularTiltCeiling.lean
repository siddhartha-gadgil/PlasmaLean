/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapEnvelope

/-! # One collision-time envelope for all six species -/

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

structure Ceiling (L S U ρ B : ℝ) (α : Fin 6 → ℝ) (H : ℝ → ℝ) : Prop where
  cont : Continuous H
  floor : ∀ ξ ≥ (0:ℝ), 2 ≤ H ξ
  budget : (∫ ξ in (0:ℝ)..S, H ξ) ≤ B
  bound : ∀ i, ∀ x ∈ Icc ρ L, ∀ ξ ≥ (0:ℝ),
    let ν := α i/x^3
    x^2 * (U * ν * (1+ν*ξ) * exp (-(ν*ξ))) ≤ H ξ

theorem ceiling (L S U : ℝ) (l : 0 < L) (s : 0 ≤ S) (u : 0 ≤ U) :
    ∃ B ≥ (0:ℝ), ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) → ∀ ρ > (0:ℝ),
      ∃ H, Ceiling L S U ρ B α H := by
  obtain ⟨C,p,f⟩ := envelope L l
  refine ⟨S*2+U*(∑ _i : Fin 6, C),by positivity,?_⟩
  intro α ha ρ hρ
  choose g c d j k using fun i => f (α i) (ha i) ρ hρ
  let H := fun ξ => 2 + U * ∑ i, g i ξ
  have b : Continuous (fun ξ => ∑ i, g i ξ) := continuous_finsetSum _ fun i _ => c i
  refine ⟨H,continuous_const.add (continuous_const.mul b),?_,?_,?_⟩
  · intro ξ hξ
    exact le_add_of_nonneg_right (mul_nonneg u (Finset.sum_nonneg fun i _ => d i ξ hξ))
  · unfold H
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((b.const_mul U).intervalIntegrable 0 S),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
      intervalIntegral.integral_finsetSum (fun i _ => (c i).intervalIntegrable _ _)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => j i S s) u) _
  intro i x hx ξ hξ
  have a := (k i x hx ξ hξ).trans
    (Finset.single_le_sum (f:=fun i => g i ξ) (fun i _ => d i ξ hξ) (Finset.mem_univ i))
  apply le_add_of_nonneg_of_le (by norm_num : (0:ℝ) ≤ 2)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left a u)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
