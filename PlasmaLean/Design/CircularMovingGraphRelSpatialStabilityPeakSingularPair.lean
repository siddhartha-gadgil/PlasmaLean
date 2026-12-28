/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSingular

/-! # Translation control for integrable singular momentum tests -/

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


theorem Control.singular_pair (law : Control F X)
    (pair : Compared A D H y s g (fun x => F (x,s)))
    (box : Box C g) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (v : TestKernel K) (v' : TestKernel K') (eq : ∀ z, K' (z+y) = K z)
    (i : Integrable E₀ Species.μ) (p : ∀ z, 0 ≤ E₀ z) (m : Measurable V₀)
    (bo : ∀ᵐ z ∂Species.μ, z.2 ∈ closedBall (0:Space) L → |V₀ z| ≤ E₀ z)
    (j : Integrable H₀ Species.μ) (p₀ : ∀ z, 0 ≤ H₀ z) (w : 0 ≤ W)
    (h₀ : (∫ z, H₀ z ∂Species.μ) ≤ d)
    (b : ∀ z : Species.Momentum, ∀ a ∈ Icc 0 |C|, a * E₀ z ≤ H₀ z + W * a)
    (a : Space) :
    |(∫ z, g z * (K' (z.1-a) * V₀ z.2) ∂ν) -
      ∫ z, g z * (K (z.1-a) * V₀ z.2) ∂ν| ≤ d + W * sensor K F a s := by
  have tr := measurePreserving_add_right (volume : Measure Space) y
  have ig := L1.integrable_coeFn g
  have a₀ := law.int v.int a s
  have l := singular_int box v.int i p m bo off a
  have r := singular_int box v'.int i p m bo off a
  rw [← Real.norm_eq_abs,integral_prod _ r,integral_prod _ l,
    ← integral_add_right_eq_self _ y]
  have ij := tr.integrable_comp_of_integrable r.integral_prod_left
  erw [← integral_sub ij l.integral_prod_left]
  have o := Measure.ae_ae_of_ae_prod off
  have k := Measure.ae_ae_of_ae_prod box
  let Y := ∫ z, H₀ z ∂Species.μ
  have pY : 0 ≤ Y := integral_nonneg p₀
  have j' := (v.int.abs.comp_sub_right a).mul_const Y
  refine (norm_integral_le_of_norm_le (j'.add (a₀.const_mul W)) ?_).trans ?_
  · filter_upwards [o,tr.quasiMeasurePreserving.ae o,k,tr.quasiMeasurePreserving.ae k,
      ig.prod_right_ae,tr.quasiMeasurePreserving.ae ig.prod_right_ae,l.prod_right_ae,
      tr.quasiMeasurePreserving.ae r.prod_right_ae,pair.phase]
      with x ox oy bx by' ix iy ix' iy' u
    have e : K' (x+y-a) = K (x-a) := by rw [show x+y-a = x-a+y by abel,eq]
    simp only [Function.comp_apply,e,Pi.add_apply] at iy' ⊢
    refine (singular_cell j p₀ b bo ix iy bx by' ox oy ix' iy').trans ?_
    rw [mul_add,mul_left_comm _ W]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u
      (abs_nonneg _)) w)
  rw [integral_add' j' (a₀.const_mul W),integral_mul_const,
    integral_sub_right_eq_self (fun x => |K x|),integral_const_mul]
  exact add_le_add ((mul_le_of_le_one_left pY v.unit).trans h₀) le_rfl

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
