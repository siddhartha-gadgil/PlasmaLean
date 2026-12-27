/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferIntrinsic
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




structure Power where
  val : ℝ → Cell → ℝ
  joint : Continuous (fun z : ℝ × Cell => val z.1 z.2)
  L : ℝ≥0
  lip : ∀ t, LipschitzWith L (val t)
  max : ℝ≥0
  bound : ∀ t u, val t u ∈ Icc 0 (max:ℝ)

structure Reg (f : ℝ → Cell → ℝ) : Prop where
  joint : Continuous (fun z : ℝ × Cell => f z.1 z.2)
  lip : ∃ L : ℝ≥0, ∀ t, LipschitzWith L (f t)
  size : ∃ C : ℝ≥0, ∀ t u, ‖f t u‖ ≤ C

theorem Power.reg (h : Power) : Reg h.val :=
  ⟨h.joint,⟨h.L,h.lip⟩,h.max,fun t u => (Real.norm_of_nonneg (h.bound t u).1).le.trans
    (h.bound t u).2⟩

theorem reg_activation (θ : Kernel.Local.Reaction.Activation 1) : Reg θ.value :=
  ⟨θ.joint,⟨θ.L,θ.lip⟩,1,fun t u => (Real.norm_of_nonneg (θ.bound t u).1).le.trans
    (θ.bound t u).2⟩

namespace Reg

variable {f g : ℝ → Cell → ℝ}

theorem mul (a : Reg f) (b : Reg g) : Reg (fun t u => f t u * g t u) := by
  obtain ⟨M,m⟩ := a.size
  obtain ⟨N,n⟩ := b.size
  obtain ⟨K,k⟩ := a.lip
  obtain ⟨L,l⟩ := b.lip
  refine ⟨a.joint.mul b.joint,⟨M*L+N*K,fun t => ?_⟩,M*N,fun t u => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm,dist_eq_norm,show f t u * g t u - f t v * g t v =
      f t u * (g t u - g t v) + g t v * (f t u - f t v) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mul,add_mul,
      mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul (m _ _) ((l t).norm_sub_le u v) (norm_nonneg _) M.coe_nonneg)
      (mul_le_mul (n _ _) ((k t).norm_sub_le u v) (norm_nonneg _) N.coe_nonneg)
  rw [norm_mul,NNReal.coe_mul]
  exact mul_le_mul (m _ _) (n _ _) (norm_nonneg _) M.coe_nonneg

theorem inv_floor {δ : ℝ} (pd : 0 < δ) (c : Continuous (fun z : ℝ × Cell => f z.1 z.2))
    (lip : ∃ L : ℝ≥0, ∀ t, LipschitzWith L (f t)) (h : ∀ t u, δ ≤ f t u) :
    Reg (fun t u => (f t u)⁻¹) := by
  obtain ⟨L,l⟩ := lip
  have pos t u := pd.trans_le (h t u)
  refine ⟨c.inv₀ (fun z => (pos z.1 z.2).ne'),⟨⟨L/(δ*δ),by positivity⟩,fun t => ?_⟩,
    ⟨δ⁻¹,by positivity⟩,fun t u => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq,inv_sub_inv (pos _ _).ne' (pos _ _).ne',abs_div,
      abs_of_pos (mul_pos (pos _ _) (pos _ _)),abs_sub_comm]
    change _ ≤ (L:ℝ) / (δ*δ) * dist u v
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (by simpa only [Real.dist_eq] using (l t).dist_le_mul u v)
      (by positivity) (mul_le_mul (h t u) (h t v) pd.le (pos _ _).le)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pos _ _).le)]
  change _ ≤ δ⁻¹
  exact one_div_le_one_div_of_le pd (h t u) |> fun l => by simpa using l
