/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpIntegral

/-! # Thin material tests with exact trace and uniformly bounded amplitude -/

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

namespace Jump

variable {r μ p ρ γ t : ℝ} {P : ℝ → Space ≃ₜ Space} {D Ω : Set Space}
    {V X B : Space → Space} {c x : Space}


structure Thin (Ω K : Set Space) (V : ℕ → Space → Space) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (V n)
  compact : ∀ n, HasCompactSupport (V n)
  inside : ∀ n, tsupport (V n) ⊆ Ω
  trace : ∀ n, EqOn (V n) id K
  bounded : ∀ n x, ‖V n x‖ ≤ ‖x‖
  zero : ∀ x ∉ K, ∀ᶠ n in atTop, V n x = 0

theorem bump {K : Set Space} (o : IsOpen Ω) (b : IsCompact K) (m : K ⊆ Ω) :
    ∃ V : Space → Space, ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ tsupport V ⊆ Ω ∧
      EqOn V id K ∧ ∀ x, ‖V x‖ ≤ ‖x‖ := by
  obtain ⟨δ,p,e⟩ := b.exists_cthickening_subset_open o m
  obtain ⟨χ,c,d,s,a⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening b.isClosed (self_subset_thickening p K)
  have r : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport,s]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have h : HasCompactSupport χ := b.cthickening.of_isClosed_subset (isClosed_tsupport χ) r
  refine ⟨χ • id,(show ContDiff ℝ 1 χ by simpa using c).smul contDiff_id,h.smul_right,
    (tsupport_smul_subset_left χ _).trans (r.trans e),?_,?_⟩
  · intro x hx
    simp [(a x).mp hx]
  intro x
  have l := d (mem_range_self x)
  simp only [Pi.smul_apply',id_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg l.1]
  exact mul_le_of_le_one_left (norm_nonneg _) l.2

theorem thin {K : Set Space} (o : IsOpen Ω) (b : IsCompact K) (m : K ⊆ Ω) (n : K.Nonempty) :
    ∃ V, Thin Ω K V := by
  have j (i : ℕ) := bump (o.inter isOpen_thickening) b
    (subset_inter m (self_subset_thickening (show (0:ℝ) < 1/(i+1:ℝ) by positivity) K))
  choose V f g u z p using j
  refine ⟨V,f,g,fun i => (u i).trans inter_subset_left,z,p,?_⟩
  intro x hx
  have q : 0 < infDist x K := (b.isClosed.notMem_iff_infDist_pos n).mp hx
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds q)] with i hi
  exact image_eq_zero_of_notMem_tsupport (fun l =>
    hi.not_ge ((mem_thickening_iff_infDist_lt n).mp (u i l).2).le)

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
