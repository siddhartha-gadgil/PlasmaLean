/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineDirectional
public import PlasmaLean.Design.CircularMovingGraphRelCapLaunch
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-! # Uniform regular gradient bounds and the two magnetic jumps -/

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
open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel
open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical
open MaxwellGroup.Kirchhoff

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

/-- On the far exterior use harmonic regularity on balls of a fixed radius. -/
theorem exterior_gradient (v : TraceVacuum l j A B D E) :
    ∃ M : ℝ, ∀ x, ‖v.correction.Y x‖ + ‖fderiv ℝ v.correction.Y x‖ ≤ M := by
  let O := core v.S v.w
  have cp : IsCompact (closure O) := v.dom.co
  obtain ⟨R,h⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  obtain ⟨C,g⟩ := (isCompact_closedBall (0:Space) (R+2)).exists_bound_of_continuousOn
    (v.correction.cy.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M,m⟩ := LaunchCap.correction v
  refine ⟨M + max C (2 ^ Module.finrank ℝ Space * (Module.finrank ℝ Space:ℝ) / 1 * M),
    fun x => add_le_add (m x) ?_⟩
  by_cases hx : x ∈ closedBall (0:Space) (R+2)
  · exact (g x hx).trans (le_max_left ..)
  rw [mem_closedBall_zero_iff,not_le] at hx
  have sub : ball x (2 * 1) ⊆ (closure O)ᶜ := by
    intro y hy t
    have q : ‖y‖ ≤ R := h y t
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add x y]
  have vac : VacuumField (closure O)ᶜ v.correction.Y := v.correction.vacuum
    isClosed_closure.isOpen_compl (fun _ t e => t (subset_closure e))
  exact ((vac.harmonicOnNhd.mono sub).norm_fderiv_le_of_norm_le
    (fun y _ => m y) one_pos).trans (le_max_right ..)

def RegularBound (Y : Space → Space) (M : ℝ) :=
  ∀ᵐ x, ‖Y x‖ ≤ M ∧ ‖fderiv ℝ Y x‖ ≤ M

structure MagneticSheets (Y : Space → Space) (F G : Map3) : Prop where
  sol : WeakSolenoidal univ Y
  bulk : ∃ M : ℝ, 0 ≤ M ∧ RegularBound Y M
  surfaces : ∃ J N : Ray → Map3, Gradients Y F G J N ∧
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
    (∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖J θ q‖ ≤ P) ∧
    (∀ θ : Ray, ∀ᵐ q ∂cellMeasure, ‖N θ q‖ ≤ Q)

theorem regular_of_sides {Y Y₁ Y₂ Y₃ : Space → Space} {P Q : Set Space}
    (c₁ : ContDiff ℝ 1 Y₁) (c₂ : ContDiff ℝ 1 Y₂)
    (k₁ : HasCompactSupport Y₁) (k₂ : HasCompactSupport Y₂)
    (b₃ : ∃ M : ℝ, ∀ x, ‖Y₃ x‖ + ‖fderiv ℝ Y₃ x‖ ≤ M)
    (eq : ∀ᵐ x, ∃ Z, Y =ᶠ[𝓝 x] Z ∧
      (if x ∈ P then Z = Y₁ else if x ∈ Q then Z = Y₂ else Z = Y₃)) :
    ∃ M : ℝ, 0 ≤ M ∧ RegularBound Y M := by
  have b {Z : Space → Space} (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z) :
      ∃ M : ℝ, ∀ x, ‖Z x‖ + ‖fderiv ℝ Z x‖ ≤ M := by
    obtain ⟨m,h⟩ := k.exists_bound_of_continuous c.continuous
    obtain ⟨n,g⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
    exact ⟨m+n,fun x => add_le_add (h x) (g x)⟩
  obtain ⟨d₁,h₁⟩ := b c₁ k₁
  obtain ⟨d₂,h₂⟩ := b c₂ k₂
  obtain ⟨d₃,h₃⟩ := b₃
  refine ⟨max d₁ (max d₂ d₃),((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (h₁ 0)).trans (le_max_left ..),?_⟩
  filter_upwards [eq] with x hx
  obtain ⟨Z,e,r⟩ := hx
  have t : ‖Z x‖ + ‖fderiv ℝ Z x‖ ≤ max d₁ (max d₂ d₃) := by
    split_ifs at r <;> subst Z
    · exact (h₁ x).trans (le_max_left ..)
    · exact (h₂ x).trans ((le_max_left ..).trans (le_max_right ..))
    exact (h₃ x).trans ((le_max_right ..).trans (le_max_right ..))
  rw [e.self_of_nhds,e.fderiv_eq]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans t,
    (le_add_of_nonneg_left (norm_nonneg _)).trans t⟩

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
