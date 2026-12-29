/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRay

/-! # A common interval of admissible comparison maps -/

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


theorem scaled_support (v : tsupport V ⊆ W) (s : ℝ) : tsupport (s • V) ⊆ W :=
  (tsupport_smul_subset_right (fun _ => s) V).trans v

theorem ray (b : IsCompact (closure E)) (o : IsOpen W) (m : closure E ⊆ W) :
    ∃ R V δ M, Ray E W R V δ M := by
  obtain ⟨φ,f⟩ := Drift.exists_cut b o m
  let V : Space → Space := φ • id
  have c : ContDiff ℝ 2 V := (f.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ ∞)).smul contDiff_id
  have k : HasCompactSupport V := f.compact.smul_right
  have h : tsupport V ⊆ W := (tsupport_smul_subset_left φ _).trans f.shell
  obtain ⟨M,p,z⟩ := size_bound c k
  obtain ⟨κ,q,a⟩ := charts
  let d := min 1 (min κ (1/4) / M)
  have pd : 0 < d := by unfold d; positivity
  have i (s : ℝ) (hs : |s| ≤ d) : |s| * M ≤ min κ (1/4) :=
    (le_div_iff₀ p).mp (hs.trans (min_le_right _ _))
  obtain ⟨u,j,l,e⟩ := clip pd
  choose R r using (fun s => a (((i _ (l s)).trans (min_le_left _ _)))
    (c.const_smul (u s)) (z (u s)) (scaled_support h (u s)))
  refine ⟨R,V,d/2,M,half_pos pd,c,h,?_,?_,?_,?_,z,?_⟩
  · intro x hx
    change φ x • x = x
    rw [show φ x = 1 from f.core hx,one_smul]
  · have g : (fun z : ℝ × Space => R z.1 z.2) =
        fun z => z.2 + u z.1 • V z.2 := funext fun z => (r z.1).chart _
    rw [Regular,g]
    exact contDiff_snd.add ((j.comp contDiff_fst).smul (c.comp contDiff_snd))
  · intro s hs
    change Chart W (fun y => s • V y) (R s)
    simpa only [show u s = s from e hs] using r s
  · intro s hs
    have w : d ≤ 1 := min_le_left _ _
    linarith only [w,hs.1]
  intro s hs
  exact (i s ((abs_lt.mpr hs).le.trans (half_le_self pd.le))).trans (min_le_right _ _)

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
