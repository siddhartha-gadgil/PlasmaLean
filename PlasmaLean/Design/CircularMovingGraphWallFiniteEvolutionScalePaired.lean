/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleJet

/-! # Length-normalized convergence of material paths and Eulerian derivatives -/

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

namespace Scale


open Hyperbolic Interior

variable {L : ℝ} (pl : 0 < L) {D E : Set Space} {I I' : Set ℝ}
    {R : ℝ → Space ≃ₜ Space} {t ε : ℝ} {B F : Space → Space}

/-- Tolerances with their units of length explicit. Only displacement
grows with length. Derivatives of order k gain the factor L⁻ᵏ. -/
structure Paired (D : Set Space) (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (L ε : ℝ) : Prop where
  speed : ∀ t ∈ I, ∀ x, ‖Material.velocity R t x‖ < ε
  displacement : ∀ t ∈ I, ∀ x, ‖R t x - x‖ < L*ε
  density : ∀ t ∈ I, ∀ x, |Nonlinear.density (R t) (R t x) - 1| < ε
  magnetic : ∀ t ∈ I, ∀ x, ‖pushField (R t) B (R t x) - B x‖ < ε
  core : ∀ t ∈ I, ∀ x ∈ closure D, ∀ F, pushField (R t) F (R t x) = F x
  shell_jets : ∀ t ∈ I, ∀ x : Space, ∀ i, ∀ w ∈ words 4,
    |Limit.jet (MHD.physical B R t) i w (R t x) - Limit.jet (MHD.quiet B t) i w x| <
      (L⁻¹)^w.length * ε
  core_jets : ∀ t ∈ I, ∀ x ∈ closure D, ∀ F : Space → Space, ∀ i, ∀ w : Limit.Word,
    |Limit.jet (MHD.physical F R t) i w (R t x) - Limit.jet (MHD.quiet F t) i w x| <
      (L⁻¹)^w.length * ε

theorem shift_size (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :
    ‖path pl R t x - x‖ = L * ‖R (L⁻¹*t) (Dilation.back L x) - Dilation.back L x‖ := by
  have e (y : Space) : L * ‖y‖ = ‖L • y‖ := by rw [norm_smul,Real.norm_of_nonneg pl.le]
  rw [e,smul_sub,path_apply,show L • Dilation.back L x = x from smul_inv_smul₀ pl.ne' _]

include pl in
theorem represent (F : Space → Space) :
    ∃ G : Space → Space, F = G ∘ Dilation.back L := by
  refine ⟨fun x => F (L • x),?_⟩
  funext x
  simp [Dilation.back,smul_inv_smul₀ pl.ne']

theorem paired (q : MapsTo (fun t => L⁻¹*t) I' I) (r : Drift.Paired D B R I ε) :
    Paired (Dilation.back L ⁻¹' D) (B ∘ Dilation.back L) (path pl R) I' L ε := by
  constructor
  · intro t ht x
    rw [velocity_eq]
    exact r.speed _ (q ht) _
  · intro t ht x
    rw [shift_size]
    exact mul_lt_mul_of_pos_left (r.displacement _ (q ht) _) pl
  · intro t ht x
    rw [density_path,back_point]
    exact r.density _ (q ht) _
  · intro t ht x
    rw [push_path,back_point]
    exact r.magnetic _ (q ht) _
  · intro t ht x hx F
    obtain ⟨G,rfl⟩ := represent pl F
    rw [closure_pull pl] at hx
    rw [push_path,back_point]
    exact r.core _ (q ht) _ hx G
  · intro t ht x i w hw
    rw [jet_difference]
    exact mul_lt_mul_of_pos_left (r.shell_jets _ (q ht) _ _ _ hw) (by positivity)
  intro t ht x hx F i w
  obtain ⟨G,rfl⟩ := represent pl F
  rw [closure_pull pl] at hx
  rw [jet_difference]
  exact mul_lt_mul_of_pos_left (r.core_jets _ (q ht) _ hx G i w) (by positivity)

end Scale

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
