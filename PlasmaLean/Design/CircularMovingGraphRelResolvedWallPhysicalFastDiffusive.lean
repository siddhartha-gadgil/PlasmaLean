/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastAbsorbed

/-! # Retaining the full inverse frequency in the angular balance -/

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

namespace Diffusive
variable {δ κ : ℝ} {Y : Law Species.μ}
/-- Completing the square keeps the entire inverse angular frequency
in the residual contribution to the phase energy. -/
theorem absorb (h : Y.Paired) (p : 0 < δ)
    (x v F : Square) (e : Y.generator 2 δ v = -F)
    (b : ‖v‖ ≤ κ^2 * ‖F‖) :
    2 * ⟪F,x⟫ ≤ Y.loss δ x + κ^2 * ‖F‖^2 := by
  have j := loss_nonneg Y p (x - v)
  simp only [Law.loss,map_sub,inner_sub_left,inner_sub_right,symm h δ x v,e,inner_neg_left] at j
  have l : ⟪F,v⟫ ≤ ‖F‖ * (κ^2 * ‖F‖) :=
    (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  unfold Law.loss
  linarith only [l,j]

theorem dipoles (k : 0 < κ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ {n : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (n i))
      {F : Phase → ℝ} (_ : Dipole F) (m : MemLp F 2 ν),
      (∀ z, F z ≠ 0 → (κ^2)⁻¹ ≤ n z.2.1 ‖z.2.2‖) → ∀ x : Square,
      2 * ⟪m.toLp F,x⟫ ≤ (multi h δ).loss δ x + κ^2 * ‖m.toLp F‖^2 := by
  filter_upwards [self_mem_nhdsWithin,fast_rate k] with δ p l
  intro n h F d m j x
  obtain ⟨v,e,b⟩ := inverse (δ:=δ) h d m (κ:=κ) fun z f => l _ (j z f)
  exact absorb (multi_paired h δ) p x v _ e b

/-- An amplitude A and momentum radius P cost P³ (A/η)² at accuracy η. -/
theorem cheap {P η A : ℝ} (k : 0 < κ) (ak : κ * A ≤ η) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ α : Fin 6 → ℝ,
    (∀ i, (κ^2)⁻¹ * P^3 ≤ α i) → ∀ (h : ∀ i, Measurable (fun r : ℝ => α i / r^3))
      (F : Phase → ℝ), Dipole F → Bound F A →
      (∀ z, F z ≠ 0 → ‖z.2.2‖ ≤ P ∧ z.2.2 ≠ 0) →
        Cheap (ν₀:=fun i r => α i / r^3) h δ η F := by
  filter_upwards [self_mem_nhdsWithin,dipoles k] with δ d w α a h F m g s
  have v (z : Phase) (b : F z ≠ 0) : (κ^2)⁻¹ ≤ α z.2.1 / ‖z.2.2‖^3 := by
    obtain ⟨u,v⟩ := s z b
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr v) 3)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) u 3)
      (by positivity)).trans (a _)
  refine ⟨A,g,fun x => (w (n:=fun i r => α i/r^3) h m g.mem v x).trans ?_⟩
  have l := (size_eq g.mem).symm.trans_le g.le
  refine add_le_add (by linarith [loss_nonneg (multi h δ) d x]) ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left l k.le).trans ak) 2

end Diffusive

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
