/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetCompact

/-! # Absolute first derivative estimates up to both sides of each sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {D E : Set Space} {φ : Space → ℝ} {B F : Space → Space}
    {L τ ε : ℝ} {P : ℝ → ℝ → Space ≃ₜ Space} {Z : ℝ → ℝ → Profile MHD.Index}

theorem regular_closure (s : Side D B) {x : Space} (hx : x ∈ closure D) :
    ContDiffAt ℝ 1 B x := by
  obtain ⟨Ω,o,m,b⟩ := s.ext
  exact b.contDiffAt (o.mem_nhds (m hx))

theorem closure_continuous (s : Side D B) (i : MHD.Index)
    (w : Limit.Word) (hw : w ∈ words 1) :
    ContinuousOn (Limit.jet (MHD.quiet B 0) i w) (closure D) := by
  intro x hx
  have b : ContDiffAt ℝ 1 (MHD.quiet B 0) x :=
    MHD.launch_regular contDiffAt_const (regular_closure s hx)
  have q := contDiffAt_pi.mp b i
  rcases w with _ | ⟨j,_ | ⟨a,w⟩⟩
  · exact q.continuousAt.continuousWithinAt
  · exact ((q.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := coordVec j))).continuousAt.continuousWithinAt
  simp [mem_words] at hw

/-- One speed tolerance gives absolute control of all seven fields
and first derivatives on the two closed material cells. -/
theorem jets_closure (d : Drift.Cut φ D E) (pL : 0 < L) (pt : 0 < τ)
    (s : Side (E \ closure D) B) (o : IsOpen E)
    (r : ∀ k ∈ Icc (-L) L, Run φ k (Icc 0 τ) B (P k) (Z k))
    (e : EquilibriumLimit φ B Z τ) (f : Side D F) (p : 0 < ε) :
    ∀ᶠ c in 𝓝 (0:ℝ),
      JetError 1 (closure D) F (P c) (Icc 0 τ) ε ∧
      JetError 1 (closure (E \ closure D)) B (P c) (Icc 0 τ) ε :=
  jets_additive d pL pt s o r e (by norm_num) f.cp s.cp Subset.rfl
    (closure_continuous f) (closure_continuous s) p

/-- Spatial regularity of the two ambient representatives on the
corresponding closed moving cells. -/
structure ClosedRegular (D E : Set Space) (F B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (I : Set ℝ) : Prop where
  core : ∀ t ∈ I, ∀ y ∈ P t '' closure D, ContDiffAt ℝ 1 (MHD.physical F P t) y
  shell : ∀ t ∈ I, ∀ y ∈ P t '' closure (E \ closure D), ContDiffAt ℝ 1 (MHD.physical B P t) y

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {t k T τ L ε : ℝ} {B F : Space → Space} {x : Space} {φ : Space → ℝ}
    {Z : ℝ → Profile MHD.Index}

theorem Run.at_boundary (h : Run φ k I B P Z) (d : Continuous φ) (ht : t ∈ I)
    (u : UniqueDiffWithinAt ℝ I t) (hx : 25/32 < φ x) (f : ContDiffAt ℝ 1 F x) :
    ContDiffAt ℝ 1 (MHD.physical F P t) (P t x) := by
  have p := h.slice _ ht
  have g : ContDiffAt ℝ 1 (affine k F t) x := by
    apply contDiffAt_pi.mpr
    rintro (_|i|i)
    · exact contDiffAt_const
    · have y : ContDiffAt ℝ 1 (fun v : Space => k • v) x := by fun_prop
      exact (contDiffAt_piLp 2).mp y i
    have y : ContDiffAt ℝ 1 (fun v => (a k t)⁻¹ ^ 2 • F v) x := by fun_prop
    exact (contDiffAt_piLp 2).mp y i
  have b := g.congr_of_eventuallyEq (h.affine_germ d ht u hx F)
  have e : ContDiffAt ℝ 1 (fun y => MHD.physical F P t (a k t • y)) ((a k t)⁻¹ • (a k t • x)) :=
    by rw [inv_smul_smul₀ p.scale.ne']; exact b
  have j := e.comp (f := fun y => (a k t)⁻¹ • y) (a k t • x) (by fun_prop)
  rw [(p.high _ hx).1]
  simpa [Function.comp_def,smul_inv_smul₀ p.scale.ne'] using j
theorem Run.closed_regular (h : Run φ k (Icc 0 τ) B P Z)
    (d : Drift.Cut φ D E) (p : 0 < τ)
    (f : Side D F) (g : Side (E \ closure D) B)
    (z : ∀ t ∈ Icc 0 τ, ContDiff ℝ 4 (Z t)) :
    ClosedRegular D E F B P (Icc 0 τ) := by
  have j := uniqueDiffOn_Icc p
  constructor
  · rintro t ht _ ⟨x,hx,rfl⟩
    have e : 25/32 < φ x := by rw [d.core (hx)]; norm_num
    exact h.at_boundary d.smooth.continuous ht (j _ ht) e
      (regular_closure f hx)
  rintro t ht _ ⟨x,hx,rfl⟩
  have r := h.slice _ ht
  have b : ContDiffAt ℝ 1 B x := regular_closure g hx
  by_cases n : x ∈ Drift.transition φ
  · have m := r.image_transition (mem_image_of_mem _ n)
    exact ((z _ ht).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).contDiffAt.congr_of_eventuallyEq
      ((h.layer_eq ht).eventuallyEq_of_mem (d.testing_open.mem_nhds m))
  by_cases l : φ x < 7/32
  · rw [(r.low _ l).1]
    have y : ContDiffAt ℝ 1 (MHD.quiet B t) x := MHD.launch_regular contDiffAt_const b
    exact y.congr_of_eventuallyEq (h.still_germ d.smooth.continuous ht (j _ ht) l B)
  exact h.at_boundary d.smooth.continuous ht (j _ ht)
    (lt_of_not_ge (fun m => n ⟨le_of_not_gt l,m⟩)) b


end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
