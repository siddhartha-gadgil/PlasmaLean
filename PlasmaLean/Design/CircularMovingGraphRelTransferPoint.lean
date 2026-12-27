/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferGain
public import PlasmaLean.Design.CircularMovingGraphRelMildTerm

/-! # Compact, matched losses and reset gains on a momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]


namespace Rate
variable {a : Block} (r : Rate a p)

theorem gain_ae (t : ℝ) (u : Fiber p) :
    ∀ᵐ y ∂μ, r.gain t u y = (r.max:ℝ) * u y +
      r.val t u * (a.count u * a.birth y - a.take u y) := by
  filter_upwards [Lp.coeFn_smul (r.val t u) (a.raw u),
    Lp.coeFn_sub (a.count u • a.profile p) (a.loss u),
    Lp.coeFn_smul (a.count u) (a.profile p),a.loss_eq u,a.profile_eq p,
    Lp.coeFn_add ((r.max:ℝ) • u) (r.signed t u),Lp.coeFn_smul (r.max:ℝ) u]
    with y l e f g h i j
  rw [gain,i,Pi.add_apply,j,Pi.smul_apply,signed,l,Pi.smul_apply,Block.raw,e,Pi.sub_apply,f,Pi.smul_apply,g,h]
  rfl

theorem box (t : ℝ) {M : ℝ} {u : Fiber p} (b : Box M u) :
    Box (r.max*M+r.J*a.H) (r.gain t u) := by
  filter_upwards [b,r.gain_ae t u,clip_ae a.M u,clip_box a.mp u] with y h e c d
  have l : a.take u y ≤ u y := by
    refine (mul_le_of_le_one_left d.1 (a.mask_range y).2).trans ?_
    rw [c,Function.comp_apply,Mild.bound]
    exact max_le (min_le_left _ _) h.1
  have n : 0 ≤ a.take u y := mul_nonneg (a.mask_range y).1 d.1
  have s := r.bound t u
  have k := a.birth_range y
  rw [e,mem_Icc]
  constructor
  · linarith only [mul_le_mul s.2 l n r.max.coe_nonneg,
      mul_nonneg s.1 (mul_nonneg (a.count_nonneg u) k.1)]
  · linarith only [mul_le_mul (r.activated t u) k.2 k.1 r.jp,
      mul_nonneg s.1 n,mul_le_mul_of_nonneg_left h.2 r.max.coe_nonneg]

theorem fuel (src : a.src ∉ fuels) (dst : a.dst ∉ fuels) (t : ℝ) (u : Fiber p) :
    ∀ᵐ y ∂μ, y.1 ∈ fuels → r.gain t u y = (r.max:ℝ) * u y := by
  filter_upwards [r.gain_ae t u] with y e h
  have i : y.1 ≠ a.src := fun j => src (j ▸ h)
  have k : y.1 ≠ a.dst := fun j => dst (j ▸ h)
  simp [e,Block.birth,Block.take,Block.mask,place,i,k]

theorem reaches (t : ℝ) {R : ℝ} (w : a.W ≤ R) (u : Fiber p)
    (h : ∀ᵐ y ∂μ, y.2 ∉ closedBall 0 R → u y = 0) :
    ∀ᵐ y ∂μ, y.2 ∉ closedBall 0 R → r.gain t u y = 0 := by
  filter_upwards [r.gain_ae t u,h] with y e f g
  have j := mt (@closedBall_subset_closedBall Space _ _ _ _ w y.2) g
  simp [e,f g,Block.birth,Block.take,Block.mask,place,a.cut _ j,a.reach _ j]
