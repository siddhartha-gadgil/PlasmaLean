/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Thin

/-! # A normal test whose bulk Dirichlet energy tends to zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal


namespace Thin
variable {d : Space → ℝ} {U : Set Space}

theorem test (c : ContDiff ℝ 2 d) (n : ℕ) :
    ClosedTest (closure U) (gradient (flatten n ∘ d)) :=
  ⟨univ,isOpen_univ,subset_univ _,(gradient_test ((smooth n).comp c)).1.contDiffOn,
    fun x _ => (gradient_test ((smooth n).comp c)).2 x⟩

theorem on_face (c : ContDiff ℝ 2 d) {x : Space} (h : d x = 0) (n : ℕ) :
    gradient (flatten n ∘ d) x = gradient d x := by
  simp [grad c,factor,h]

theorem bounded (c : ContDiff ℝ 2 d) (n : ℕ) (x : Space) :
    ‖gradient (flatten n ∘ d) x‖^2 ≤ ‖gradient d x‖^2 := by
  have l : 0 ≤ factor n (d x) := by unfold factor; positivity
  have t : factor n (d x) ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  rw [grad c,norm_smul,Real.norm_eq_abs,abs_of_nonneg l]
  exact pow_le_pow_left₀ (mul_nonneg l (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) t) _

theorem vanishing_cost (c : ContDiff ℝ 2 d) (cp : IsCompact (closure U)) :
    Tendsto (fun n => ∫ x in U, ‖gradient (flatten n ∘ d) x‖^2) atTop (𝓝 0) := by
  have a : IntegrableOn (fun x => ‖gradient d x‖^2) U :=
    ((((gradient_test c).1.continuous.norm.pow 2).continuousOn.integrableOn_compact
      cp).mono_set subset_closure)
  rw [← integral_zero (α := Space) (G := ℝ) (μ := volume.restrict U)]
  apply tendsto_integral_of_dominated_convergence _ _ a
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bounded c n x
  · filter_upwards [ae_restrict_of_ae (on_zero c)] with x hx
    by_cases e : d x = 0
    · simp only [on_face c e,hx e,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact tendsto_const_nhds
    simp_rw [grad c]
    simpa using (((decay e).smul_const (gradient d x)).norm.pow 2)
  intro n
  exact ((gradient_test ((smooth n).comp c)).1.continuous.norm.pow 2).aestronglyMeasurable

end Thin

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
