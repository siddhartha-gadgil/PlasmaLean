/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpSlice

/-! # A regular family of radial comparison maps fixing the conducting wall -/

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

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


/-- Comparison only. The parameter is relative size change, not physical time. -/
structure Ray (E W : Set Space) (R : ℝ → Space ≃ₜ Space) (V : Space → Space)
    (δ M : ℝ) : Prop where
  positive : 0 < δ
  smooth : ContDiff ℝ 2 V
  supported : tsupport V ⊆ W
  identity : EqOn V id (closure E)
  regular : Regular R
  charts : ∀ s ∈ Ioo (-δ) δ, Chart W (s • V) (R s)
  scale : ∀ s ∈ Ioo (-δ) δ, 0 < 1+s
  size : ∀ s : ℝ, Size (s • V) (|s| * M)
  small : ∀ s ∈ Ioo (-δ) δ, |s| * M ≤ 1/4

theorem size_bound (c : ContDiff ℝ 2 V) (k : HasCompactSupport V) :
    ∃ M > (0:ℝ), ∀ s : ℝ, Size (s • V) (|s| * M) := by
  obtain ⟨A,a⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨B,b⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by norm_num))
  let M := max 1 (max A B)
  have h := le_max_right (1:ℝ) (max A B)
  refine ⟨M,one_pos.trans_le (le_max_left _ _),?_⟩
  intro s x
  rw [Pi.smul_apply,norm_smul,fderiv_const_smul (c.differentiable (by norm_num) x),
    norm_smul,Real.norm_eq_abs]
  exact ⟨mul_le_mul_of_nonneg_left ((a x).trans ((le_max_left _ _).trans h)) (abs_nonneg _),
    mul_le_mul_of_nonneg_left ((b x).trans ((le_max_right _ _).trans h)) (abs_nonneg _)⟩

theorem clip {d : ℝ} (p : 0 < d) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ (∀ s, |u s| ≤ d) ∧ EqOn u id (Ioo (-(d/2)) (d/2)) := by
  obtain ⟨χ,c,b,e,l⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (isOpen_Ioo (a := -d) (b := d)) (isClosed_Icc (a := -(d/2)) (b := d/2))
    (Icc_subset_Ioo (by linarith) (by linarith))
  refine ⟨fun s => χ s * s,(show ContDiff ℝ 2 χ by simpa using c).mul contDiff_id,?_,?_⟩
  · intro s
    change |χ s * s| ≤ d
    by_cases h : s ∈ Ioo (-d) d
    · have i := b (mem_range_self s)
      rw [abs_mul,abs_of_nonneg i.1]
      exact (mul_le_of_le_one_left (abs_nonneg s) i.2).trans (abs_lt.mpr h).le
    rw [show χ s = 0 from by_contra (fun n => h (e ▸ (show s ∈ Function.support χ from n))),
      zero_mul,abs_zero]
    exact p.le
  intro s hs
  change χ s * s = id s
  rw [(l s).mp (Ioo_subset_Icc_self hs),one_mul,id]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
