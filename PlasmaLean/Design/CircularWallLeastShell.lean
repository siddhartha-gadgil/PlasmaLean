/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallHilbertMin

/-! # Minimization at fixed pairings with all smooth closed one-forms -/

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

abbrev ShellL2 (D : Set Space) := Lp Space 2 (volume.restrict D)

def ClosedTest (D : Set Space) (F : Space → Space) :=
  ∃ U : Set Space, IsOpen U ∧ D ⊆ U ∧ ContDiffOn ℝ 1 F U ∧
    ∀ x ∈ U, curlOp (fderiv ℝ F x) = 0

def Moments (D : Set Space) (B V : Space → Space) :=
  ∀ F : Space → Space, ClosedTest D F →
    (∫ x in D, inner ℝ (V x) (F x)) = ∫ x in D, inner ℝ (B x) (F x)

theorem shell_mem {D : Set Space} (cp : IsCompact D) {B : Space → Space}
    (cb : ContinuousOn B D) : MemLp B 2 (volume.restrict D) :=
  (memLp_two_iff_integrable_sq_norm (cb.aestronglyMeasurable cp.measurableSet)).mpr
    ((cb.norm.pow 2).integrableOn_compact cp)

theorem ClosedTest.mem {D : Set Space} {F : Space → Space} (h : ClosedTest D F)
    (cp : IsCompact D) : MemLp F 2 (volume.restrict D) := by
  obtain ⟨U,_,sub,c,_⟩ := h
  exact shell_mem cp (c.continuousOn.mono sub)

theorem shell_inner {D : Set Space} (v : ShellL2 D) {F : Space → Space}
    (h : MemLp F 2 (volume.restrict D)) :
    inner ℝ v (h.toLp F) = ∫ x in D, inner ℝ (v x) (F x) := by
  rw [L2.inner_def]
  exact integral_congr_ae (h.coeFn_toLp.mono fun x e => by dsimp only; rw [e])

def LeastShell (D : Set Space) (B : Space → Space) (v : ShellL2 D) :=
  Moments D B v ∧
  (∀ z : ShellL2 D, (∀ F, ClosedTest D F → (∫ x in D, inner ℝ (z x) (F x)) = 0) →
    inner ℝ v z = 0) ∧
  ∀ u : ShellL2 D, Moments D B u → ‖u‖^2 = ‖v‖^2 + ‖u-v‖^2

theorem least_shell {D : Set Space} (cp : IsCompact D) {B : Space → Space}
    (cb : ContinuousOn B D) : ∃ v : ShellL2 D, LeastShell D B v := by
  let S : Set (ShellL2 D) := {w | ∃ F, ∃ h : ClosedTest D F, (h.mem cp).toLp F = w}
  have hb := shell_mem cp cb
  have iff (v : ShellL2 D) : (∀ w ∈ S, inner ℝ v w = inner ℝ (hb.toLp B) w) ↔ Moments D B v := by
    have key (F) (h : ClosedTest D F) : inner ℝ (hb.toLp B) ((h.mem cp).toLp F) =
        ∫ x in D, inner ℝ (B x) (F x) := by
      rw [shell_inner]
      exact integral_congr_ae (hb.coeFn_toLp.mono fun x e => by dsimp only; rw [e])
    constructor
    · intro a F h
      rw [← shell_inner v (h.mem cp),a _ ⟨F,h,rfl⟩,key F h]
    · rintro a _ ⟨F,h,rfl⟩
      rw [key F h,shell_inner,a F h]
  obtain ⟨v,m,o,py⟩ := hilbert_min S (hb.toLp B)
  refine ⟨v,(iff v).mp m,?_,fun u hu => py u ((iff u).mpr hu)⟩
  intro z hz
  apply o z
  rintro _ ⟨F,h,rfl⟩
  rw [shell_inner,hz F h]

end Persist

end PlasmaLean.Circular.Construction.Flow
