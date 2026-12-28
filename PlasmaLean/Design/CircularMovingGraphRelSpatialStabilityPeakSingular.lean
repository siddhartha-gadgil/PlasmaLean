/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTruncate

/-! # Integrable singular tests in translated momentum cells -/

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

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


open RelJump

variable {E₀ V₀ H₀ : Species.Momentum → ℝ} {W a₀ : ℝ} {u₁ : Space}


theorem singular_int (ig : Box C g) (ik : Integrable K) (i : Integrable E₀ Species.μ)
    (p : ∀ z, 0 ≤ E₀ z) (m : Measurable V₀)
    (bo : ∀ᵐ z ∂Species.μ, z.2 ∈ closedBall (0:Space) L → |V₀ z| ≤ E₀ z)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0) (a : Space) :
    Integrable (fun z => g z * (K (z.1-a) * V₀ z.2)) ν := by
  refine ((ik.abs.comp_sub_right a).mul_prod (i.const_mul |C|)).mono' ?_ ?_
  · exact (Lp.stronglyMeasurable g).aestronglyMeasurable.mul
      (((ik.comp_sub_right a).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (m.comp measurable_snd).aestronglyMeasurable)
  filter_upwards [ig,off,Measure.quasiMeasurePreserving_snd.ae bo] with z b h j
  simp only [norm_mul,Real.norm_eq_abs]
  by_cases u : z.2.2 ∈ closedBall 0 L
  · rw [abs_of_nonneg b.1,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (b.2.trans (le_abs_self _)) (j u) (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  rw [h u,abs_zero,zero_mul]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (p _))

theorem singular_cell {g g' : Species.Momentum → ℝ}
    (i : Integrable H₀ Species.μ) (p : ∀ z, 0 ≤ H₀ z)
    (j : ∀ z : Species.Momentum, ∀ a ∈ Icc 0 |C|, a * E₀ z ≤ H₀ z + W * a)
    (bo : ∀ᵐ z ∂Species.μ, z.2 ∈ closedBall (0:Space) L → |V₀ z| ≤ E₀ z)
    (ig : Integrable g Species.μ) (ig' : Integrable g' Species.μ)
    (bg : ∀ᵐ z ∂Species.μ, g z ∈ Icc 0 C) (bg' : ∀ᵐ z ∂Species.μ, g' z ∈ Icc 0 C)
    (off : ∀ᵐ z ∂Species.μ, z.2 ∉ closedBall (0:Space) L → g z = 0)
    (off' : ∀ᵐ z ∂Species.μ, z.2 ∉ closedBall (0:Space) L → g' z = 0)
    (kg : Integrable (fun z => g z * (a₀ * V₀ z)) Species.μ)
    (kg' : Integrable (fun z => g' z * (a₀ * V₀ z)) Species.μ) :
    ‖(∫ z, g' z * (a₀ * V₀ z) ∂Species.μ) - ∫ z, g z * (a₀ * V₀ z) ∂Species.μ‖ ≤
    |a₀| * ((∫ z, H₀ z ∂Species.μ) + W * ∫ z, |g' z - g z| ∂Species.μ) := by
  have t : Integrable (fun z => W * |g' z - g z|) Species.μ := (ig'.sub ig).abs.const_mul W
  rw [← integral_sub kg' kg,← integral_const_mul,← integral_add i t,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((i.add t).const_mul _)
  filter_upwards [bo,bg,bg',off,off'] with z b u v f f'
  simp only [Pi.add_apply,←sub_mul,norm_mul,Real.norm_eq_abs]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases h : z.2 ∈ closedBall (0:Space) L
  · refine (mul_le_mul_of_nonneg_left (b h) (abs_nonneg _)).trans (j z _ ⟨abs_nonneg _,?_⟩)
    have k := le_abs_self C
    exact abs_le.mpr ⟨by linarith [u.2,v.1],by linarith [u.1,v.2]⟩
  rw [f h,f' h,sub_self,abs_zero,zero_mul,mul_zero,add_zero]
  exact p _

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
