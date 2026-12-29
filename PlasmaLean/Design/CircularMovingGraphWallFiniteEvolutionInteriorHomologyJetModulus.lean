/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetScale

/-! # A rate modulus uniform over the affine part of the device -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {t k T τ L ε : ℝ} {B F : Space → Space} {x : Space} {φ : Space → ℝ}
    {Z : ℝ → Profile MHD.Index}

theorem factor_continuous (t : ℝ) (i : MHD.Index) (w : Limit.Word) :
    ContinuousAt (fun z : ℝ × ℝ => factor z.1 z.2 i w) (0,t) := by
  have c : ContinuousAt (fun z : ℝ × ℝ => a z.1 z.2) (0,t) := by unfold a; fun_prop
  have b := c.inv₀ (by simp)
  rcases i with i | i | i
  · exact (b.pow _).mul ((b.pow _).sub continuousAt_const)
  · exact (b.pow _).mul continuousAt_fst
  exact (b.pow _).sub continuousAt_const

theorem factor_zero (t : ℝ) (i : MHD.Index) (w : Limit.Word) : factor 0 t i w = 0 := by
  rcases i with i | i | i <;> simp [factor]

theorem factor_small (τ : ℝ) (i : MHD.Index) (w : Limit.Word) (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 τ, |factor k t i w| < ε := by
  let s := {z : ℝ × ℝ | |factor z.1 z.2 i w| < ε}
  have h : {(0:ℝ)} ×ˢ Icc (0:ℝ) τ ⊆ interior s := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    obtain rfl : r = 0 := hr
    exact mem_interior_iff_mem_nhds.mpr ((factor_continuous t i w).abs
      (gt_mem_nhds (by simp [factor_zero,p])))
  obtain ⟨l,n,ol,_,a,b,g⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior h
  filter_upwards [ol.mem_nhds (a rfl)] with k hk t ht
  exact interior_subset (g (show (k,t) ∈ l ×ˢ n from ⟨hk,b ht⟩))

theorem basic_regular : ContDiff ℝ ∞ basic := by
  apply contDiff_pi.mpr
  rintro (_|i|i)
  · exact contDiff_const
  · have c : ContDiff ℝ ∞ (id : Space → Space) := contDiff_id
    exact (contDiff_piLp 2).mp c i
  exact contDiff_const

theorem reference_bound (F : Space → Space) (t : ℝ) (i : MHD.Index)
    (w : Limit.Word) (x : Space) :
    |Limit.jet (reference F i) i w x| ≤
      (1 + |Limit.jet basic i w x|) * (1 + |Limit.jet (MHD.quiet F t) i w x|) := by
  have g (b c : ℝ) : |b| ≤ (1+|b|)*(1+|c|) ∧ |c| ≤ (1+|b|)*(1+|c|) := by
    constructor <;> nlinarith only [abs_nonneg b,abs_nonneg c,mul_nonneg (abs_nonneg b)
      (abs_nonneg c)]
  rcases i with i | i | i
  · exact (g _ _).1
  · exact (g _ _).1
  exact (g _ _).2

/-- The tolerance works for both fields at once. The normalization
allows arbitrary growth of higher derivatives towards a sheet. -/
theorem affine_modulus (τ : ℝ) (s : HasCompactSupport φ) (p : 0 < ε) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc 0 τ,
      ∀ x ∈ tsupport φ, ∀ F : Space → Space,
      |factor k t i w * Limit.jet (reference F i) i w x| <
        ε * (1 + |Limit.jet (MHD.quiet F t) i w x|) := by
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset _).mpr
  intro w _
  have c : Continuous (Limit.jet basic i w) := continuous_iff_continuousAt.mpr fun _ =>
    (Drift.jet_smooth basic_regular.contDiffAt i w).continuousAt
  obtain ⟨C,b⟩ := s.exists_bound_of_continuousOn c.continuousOn
  have q : 0 < 1+|C| := by positivity
  filter_upwards [factor_small τ i w (div_pos p q)] with k h t ht x hx F
  have y := (lt_div_iff₀ q).mp (h t ht)
  have l : |Limit.jet basic i w x| ≤ |C| := (b x hx).trans (le_abs_self _)
  have f := (mul_le_mul_of_nonneg_left (add_le_add_right l 1)
    (abs_nonneg (factor k t i w))).trans_lt y
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (reference_bound F t i w x) (abs_nonneg _)).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right f (by positivity)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
