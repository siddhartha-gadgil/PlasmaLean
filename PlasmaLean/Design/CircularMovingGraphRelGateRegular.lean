/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTransferPhysical

/-! # Regularity of the local power and activation formulas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

namespace Reg

variable {f g : ℝ → Cell → ℝ}

theorem constant (x : ℝ) : Reg (fun _ _ => x) :=
  ⟨continuous_const,⟨0,fun _ => LipschitzWith.const _⟩,‖x‖₊,fun _ _ => le_rfl⟩

theorem add (a : Reg f) (b : Reg g) : Reg (fun t u => f t u + g t u) := by
  obtain ⟨K,k⟩ := a.lip
  obtain ⟨L,l⟩ := b.lip
  obtain ⟨A,i⟩ := a.size
  obtain ⟨B,j⟩ := b.size
  exact ⟨a.joint.add b.joint,⟨K+L,fun t => (k t).add (l t)⟩,A+B,
    fun t u => (norm_add_le _ _).trans (add_le_add (i t u) (j t u))⟩

theorem sub (a : Reg f) (b : Reg g) : Reg (fun t u => f t u - g t u) := by
  obtain ⟨K,k⟩ := a.lip
  obtain ⟨L,l⟩ := b.lip
  obtain ⟨A,i⟩ := a.size
  obtain ⟨B,j⟩ := b.size
  exact ⟨a.joint.sub b.joint,⟨K+L,fun t => (k t).sub (l t)⟩,A+B,
    fun t u => (norm_sub_le _ _).trans (add_le_add (i t u) (j t u))⟩

theorem smoothOn {A B : ℝ} {h : ℝ → ℝ} (a : Reg f) (m : ∀ t u, f t u ∈ Icc A B)
    (d : ContDiffOn ℝ 1 h (Icc A B)) : Reg (fun t u => h (f t u)) := by
  obtain ⟨K,k⟩ := a.lip
  obtain ⟨L,l⟩ := d.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  obtain ⟨M,y⟩ := isCompact_Icc.exists_bound_of_continuousOn d.continuousOn
  refine ⟨d.continuousOn.comp_continuous a.joint (fun z => m _ _),
    ⟨L*K,fun t => ?_⟩,M.toNNReal,fun t u => (y _ (m t u)).trans (le_coe_toNNReal _)⟩
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_mul,mul_assoc]
  exact (l.dist_le_mul _ (m t u) _ (m t v)).trans
    (mul_le_mul_of_nonneg_left ((k t).dist_le_mul u v) L.coe_nonneg)

theorem smooth {h : ℝ → ℝ} (a : Reg f) (d : ContDiff ℝ 1 h) :
    Reg (fun t u => h (f t u)) := by
  obtain ⟨M,m⟩ := a.size
  refine a.smoothOn (A := -M) (B := M) (fun t u => ?_) d.contDiffOn
  exact abs_le.mp (m t u)

theorem switch (a : Reg f) : Reg (fun t u => smoothTransition (f t u)) :=
  a.smooth smoothTransition.contDiff

theorem range (a : Reg f) (h : ∀ t u, f t u ∈ Icc 0 1) :
    ∃ b : Activation 1, b.value = f := by
  obtain ⟨L,l⟩ := a.lip
  exact ⟨⟨f,a.joint,h,L,l⟩,rfl⟩

theorem power (a : Reg f) {M : ℝ} (p : 0 ≤ M) (h : ∀ t u, f t u ∈ Icc 0 M) :
    ∃ b : Power, b.val = f ∧ b.max = ⟨M,p⟩ := by
  obtain ⟨L,l⟩ := a.lip
  exact ⟨⟨f,a.joint,L,l,⟨M,p⟩,h⟩,rfl,rfl⟩

end Reg

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
