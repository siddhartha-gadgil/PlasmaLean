/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMinimum

/-! # Removing the nonzero normal traces from the domain problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- The two distributional operators in L² and vanishing weak normal trace. -/
def ZeroGraph (D : Set Space) (B : Space → Space) (X : ShellL2 D) : Prop :=
  ∃ (d : L2box D ℝ) (Q : ShellL2 D), WeakFrozen D B X Q ∧
    ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → green D X d φ = 0

theorem green_sub (cp : IsCompact (closure D)) (X Y : ShellL2 D) (d e : L2box D ℝ)
    {φ : Space → ℝ} (c : ContDiff ℝ 1 φ) :
    green D (X-Y) (d-e) φ = green D X d φ - green D Y e φ := by
  have g : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (c.continuous_fderiv one_ne_zero)
  simp only [green,tested (mem cp g),tested (mem cp c.continuous),inner_sub_left]
  ring

theorem frozen_sub {B : Space → Space} (s : WallPath.Side D B)
    {X Y Q R : ShellL2 D} (a : WeakFrozen D B X Q) (b : WeakFrozen D B Y R) :
    WeakFrozen D B (X-Y) (Q-R) := by
  obtain ⟨Ω,o,t,d⟩ := s.ext
  intro A c z
  have h := a A c z
  have e := b A c z
  simp only [tested (mem s.cp c.continuous),tested (field_test s.cp s.md o t d c),
    inner_sub_left] at h e ⊢
  rw [h,e]

theorem zero_difference {B : Space → Space} (s : WallPath.Side D B)
    {X Y Q R : ShellL2 D} {d e : L2box D ℝ} (a : WeakFrozen D B X Q)
    (b : WeakFrozen D B Y R)
    (t : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → green D X d φ = green D Y e φ) :
    ZeroGraph D B (X-Y) := by
  refine ⟨d-e,Q-R,frozen_sub s a b,fun φ c => ?_⟩
  rw [green_sub s.cp _ _ _ _ c,t φ c,sub_self]

theorem subtract_lift (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) {w : Dilation.KineticSpace v}
    (h : Intrinsic v i o Ψ ρ σ w) :
    ∃ x : s.V, ZeroGraph (Core v) v.F (coreField v ρ (w-s.j x)) ∧
      ZeroGraph (Middle v) v.G (shellField v σ (w-s.j x)) := by
  obtain ⟨f,g,d,e,Q,R,hf,hg,a,b,j,l⟩ := h
  obtain ⟨k⟩ := labels_exist u s pm pg
  obtain ⟨r⟩ := strain_exists u s pm pp pq pg
  obtain ⟨_,_,t⟩ := right_inverse_bound u s k pm pp pq pg hr hs
  obtain ⟨x,n,m,_⟩ := t f g hf hg
  refine ⟨x,?_,?_⟩
  · rw [map_sub]
    apply zero_difference (WallPath.inner_side v) a.2 (core_strain u s r hr x).2
      (d:=d) (e:=r.d₁ x)
    intro φ c
    rw [j φ c,core_trace u s r k hr x c,n]
  rw [map_sub]
  apply zero_difference (WallPath.middle_side u) b.2 (shell_strain u s r hs x).2
    (d:=e) (e:=r.d₂ x)
  intro φ c
  rw [l φ c,shell_trace u s r k hs x c,n,m]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
