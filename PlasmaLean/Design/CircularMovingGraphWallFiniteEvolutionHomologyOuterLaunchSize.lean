/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCandidate

/-! # Linear growth of the displacement and its first derivatives -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space} {A : ℝ → Space → Space}

theorem initial_size {K : Set Space} (b : IsCompact K)
    (c : ContDiff ℝ 2 (Function.uncurry A)) (z : A 0 = 0)
    (h : ∀ t, tsupport (A t) ⊆ K) :
    ∃ M > (0:ℝ), ∀ t : ℝ, |t| ≤ 1 → Size (A t) (M*|t|) := by
  let Y := fun t x => (A t x,fderiv ℝ (A t) x)
  have i : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Space => A p.1)) :=
    c.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have d : ContDiff ℝ 1 (Function.uncurry Y) :=
    (c.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).prodMk (i.fderiv contDiff_snd (by norm_num))
  let T := Icc (-1:ℝ) 1
  obtain ⟨L,l⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod b).exists_bound_of_continuousOn
    (time_cont d one_ne_zero).continuousOn
  refine ⟨max L 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t ht x
  by_cases k : x ∈ K
  · have r (s : ℝ) (_ : s ∈ T) := (time_diff d one_ne_zero s x).hasDerivWithinAt (s:=T)
    have j (s : ℝ) (hs : s ∈ T) : ‖deriv (fun t => Y t x) s‖ ≤ max L 1 :=
      (l (s,x) ⟨hs,k⟩).trans (le_max_left _ _)
    have g := (convex_Icc (𝕜:=ℝ) (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      r j (show (0:ℝ) ∈ T by simp [T]) (abs_le.mp ht)
    have q : Y 0 x = 0 := by simp [Y,z]
    rw [q,sub_zero,sub_zero,Real.norm_eq_abs] at g
    exact ⟨(norm_fst_le (Y t x)).trans g,(norm_snd_le (Y t x)).trans g⟩
  have e := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport (A t) from fun n => k (h t n))
  rw [e.self_of_nhds,e.fderiv_eq]
  have j : 0 ≤ max L 1 * |t| := by positivity
  simp [j]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
