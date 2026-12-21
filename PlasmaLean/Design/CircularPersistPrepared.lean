/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistTubeBounds

/-! # Complex data for the first step and all nearby trial curves -/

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

open RotationSeries

variable {S : Set Plane} {T : Plane → Plane} {ρ : Plane → ℝ}
  {P : Angles → Angles} {q : Angles → ℂ} {Y : ℝ → Plane} {X : ℂ → Angles} {Ω : ℝ}
  {H I : ℝ → ℝ}

def PreparedGraph (S : Set Plane) (T : Plane → Plane) (ρ : Plane → ℝ)
    (H I : ℝ → ℝ) (Ω : ℝ) :=
  ∃ (P : Angles → Angles) (q : Angles → ℂ) (X : ℂ → Angles),
    HolPatch S T ρ P q ∧ (∀ t : ℝ, X t = center H I t) ∧
    ∀ γ : ℝ, 0 < γ → ∃ M K J R d w C : ℝ,
      1 ≤ M ∧ 0 < R ∧ 0 < d ∧ d ≤ 1/8 ∧ 0 < w ∧ 0 < C ∧
      (∀ z : ℂ, |z.im| < w → AnalyticAt ℂ X z ∧ P (X z) = X (z+Ω)) ∧
      (∀ ω e : ℝ, C*|ω-Ω| ≤ e → Trial P X q H I ω γ M w (d/2) e) ∧
      ∀ (Y : ℂ → Angles) (ω v e : ℝ), 0 < v → C*|ω-Ω| ≤ d →
        Trial P Y q H I ω γ M v d e →
        StepData P Y q ω v M K γ e J R ∧ Reality P Y q

theorem height_bound (a : AnalyticOnNhd ℝ I univ) (pi : Function.Periodic I (2*π)) :
    ∃ N : ℝ, ∀ t, |deriv I t| ≤ N := by
  have ci : ContDiff ℝ 1 I := a.contDiff
  have cd := ci.continuous_deriv le_rfl
  obtain ⟨N,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    cd.continuousOn
  have per : Function.Periodic (deriv I) (2*π) := by
    intro t
    rw [← deriv_comp_add_const,show (fun u => I (u+2*π)) = I from funext pi]
  refine ⟨N,fun t => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn
  have le := b _ (Ico_subset_Icc_self hn)
  rwa [per.sub_zsmul_eq n,Real.norm_eq_abs] at le

end Persist

end PlasmaLean.Circular.Construction.Flow
