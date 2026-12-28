/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakForce

/-! # From momentumwise translation to a velocity-integrated discrepancy -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}


def countCeiling (L C : ℝ) := Species.μ.real (allSlots L) * |C|

theorem count_nonneg (L C : ℝ) : 0 ≤ countCeiling L C := by
  unfold countCeiling
  positivity

theorem count_bound {g : Species.Momentum → ℝ}
    (a : ∀ᵐ z ∂Species.μ, g z ∈ Icc 0 C)
    (o : ∀ᵐ z ∂Species.μ, z.2 ∉ closedBall 0 L → g z = 0) :
    (∫ z, |g z| ∂Species.μ) ≤ countCeiling L C := by
  have l : Integrable ((allSlots L).indicator (fun _ => |C|)) Species.μ :=
    (integrable_indicator_iff (slots_meas _)).mpr (integrableOn_const (allSlots_finite L))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le l ?_).trans ?_
  · filter_upwards [a,o] with z b h
    by_cases e : z ∈ allSlots L
    · rw [indicator_of_mem e,Real.norm_eq_abs,abs_abs,abs_of_nonneg b.1]
      exact b.2.trans (le_abs_self _)
    rw [indicator_of_notMem e,h (fun r => e ⟨mem_univ _,r⟩),abs_zero,norm_zero]
  rw [integral_indicator (slots_meas _),setIntegral_const,smul_eq_mul]
  exact le_rfl

theorem paired {g g' a a' : Species.Momentum → ℝ}
    (ig : Integrable g Species.μ) (ih : Integrable g' Species.μ)
    (i : Integrable (fun z => g z * a z) Species.μ)
    (j : Integrable (fun z => g' z * a' z) Species.μ)
    (o : ∀ᵐ z ∂Species.μ, z.2 ∉ closedBall 0 L → g z = 0)
    (n : ∀ᵐ z ∂Species.μ, z.2 ∉ closedBall 0 L → g' z = 0)
    (d : ∀ z : Species.Momentum, z.2 ∈ closedBall 0 L → ‖a' z‖ ≤ X)
    (l : ∀ z : Species.Momentum, z.2 ∈ closedBall 0 L → ‖a' z - a z‖ ≤ U) :
    ‖(∫ z, g' z * a' z ∂Species.μ) - ∫ z, g z * a z ∂Species.μ‖ ≤
    (∫ z, |g' z - g z| ∂Species.μ) * X + (∫ z, |g z| ∂Species.μ) * U := by
  rw [← integral_sub j i,← integral_mul_const,← integral_mul_const]
  have m := (ih.sub ig).abs.mul_const X
  have k := ig.abs.mul_const U
  simp only [Pi.sub_apply] at m
  rw [← integral_add m k]
  apply norm_integral_le_of_norm_le (m.add k)
  filter_upwards [o,n] with z h b
  simp only [Pi.add_apply]
  by_cases hz : z.2 ∈ closedBall 0 L
  · rw [show g' z * a' z - g z * a z = (g' z-g z) * a' z + g z * (a' z-a z) by ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (d z hz) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (l z hz) (norm_nonneg _))
  simp [h hz,b hz]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
