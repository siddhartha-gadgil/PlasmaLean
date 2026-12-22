/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutEquivalence

/-! # Projection on the closed forms in a fixed physical region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {D : Set Space}

def NullMoments (D : Set Space) : Set (ShellL2 D) :=
  {z | ∀ F, ClosedTest D F → (∫ x in D, inner ℝ (z x) (F x)) = 0}

structure ShellProjection (D : Set Space) (b v : ShellL2 D) : Prop where
  residual : b-v ∈ NullMoments D
  normal : ∀ z ∈ NullMoments D, inner ℝ v z = 0

theorem null_iff (cp : IsCompact D) (b v : ShellL2 D) :
    b - v ∈ NullMoments D ↔ Moments D b v := by
  have h (F) (hf : ClosedTest D F) :
      (∫ x in D, inner ℝ ((b-v : ShellL2 D) x) (F x)) = 0 ↔
      (∫ x in D, inner ℝ (v x) (F x)) = ∫ x in D, inner ℝ (b x) (F x) := by
    rw [← shell_inner _ (hf.mem cp),← shell_inner v (hf.mem cp),
      ← shell_inner b (hf.mem cp),inner_sub_left,sub_eq_zero,eq_comm]
  exact ⟨fun m F hf => (h F hf).mp (m F hf),fun m F hf => (h F hf).mpr (m F hf)⟩

theorem LeastShell.projection {B : Space → Space} {v : ShellL2 D}
    (a : LeastShell D B v) (cp : IsCompact D) (hb : MemLp B 2 (volume.restrict D)) :
    ShellProjection D (hb.toLp B) v := by
  refine ⟨(null_iff cp _ _).mpr ?_,a.2.1⟩
  intro F hf
  rw [a.1 F hf]
  exact integral_congr_ae (hb.coeFn_toLp.mono fun x e => by dsimp only; rw [e])

theorem null_sub (cp : IsCompact D) {x y : ShellL2 D}
    (hx : x ∈ NullMoments D) (hy : y ∈ NullMoments D) : x-y ∈ NullMoments D :=
  (null_iff cp _ _).mpr fun F hf => (hy F hf).trans (hx F hf).symm

theorem ShellProjection.sub (cp : IsCompact D) {a b v w : ShellL2 D}
    (p : ShellProjection D a v) (q : ShellProjection D b w) : ShellProjection D (a-b) (v-w) := by
  constructor
  · rw [sub_sub_sub_comm]
    exact null_sub cp p.residual q.residual
  · intro z hz
    rw [inner_sub_left,p.normal z hz,q.normal z hz,sub_zero]

theorem ShellProjection.le {a v : ShellL2 D} (p : ShellProjection D a v) : ‖v‖ ≤ ‖a‖ := by
  have h := p.normal _ p.residual
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at h
  nlinarith [real_inner_le_norm v a,norm_nonneg a,norm_nonneg v]

theorem ShellProjection.closed {F : Space → Space} (cp : IsCompact D) (h : ClosedTest D F) :
    ShellProjection D ((h.mem cp).toLp F) ((h.mem cp).toLp F) := by
  refine ⟨(null_iff cp _ _).mpr (fun _ _ => rfl),?_⟩
  intro z hz
  rw [real_inner_comm,shell_inner,hz F h]

end Persist

end PlasmaLean.Circular.Construction.Flow
