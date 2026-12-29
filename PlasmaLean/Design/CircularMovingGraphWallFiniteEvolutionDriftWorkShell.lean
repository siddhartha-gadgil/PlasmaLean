/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWorkPull

/-! # The shell traction is unchanged by the compact transition -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.difference (h : Slice φ c P t) (d : Continuous φ)
    (a : ∀ y ∈ P t '' transition φ, X =ᶠ[𝓝 y] Z) (B : Space → Space)
    (μ p ρ γ : ℝ) (x : Space) :
    piolaWork B P μ p ρ γ t (Z ∘ P t) x - first (Z ∘ P t) B (μ*p) x =
    piolaWork B P μ p ρ γ t (X ∘ P t) x - first (X ∘ P t) B (μ*p) x := by
  by_cases k : x ∈ transition φ
  · have e := (a _ (mem_image_of_mem _ k)).comp_tendsto ((P t).continuous.tendsto x)
    simp only [piolaWork,first,fieldDiv,e.fderiv_eq,e.self_of_nhds]
  rw [h.off_work d k,h.off_work d k,sub_self,sub_self]

theorem Slice.shell_work (h : Slice φ c P t) (d : Cut φ D E) (s : Side (E \ D) B)
    (z : TestOn (P t '' (E \ D)) Z) (b : Balance (testing φ) B P μ p ρ γ t) :
    (∫ x in P t '' (E \ D), spatialWork B P μ p ρ γ t Z x) =
      ∫ x in E \ D, first (Z ∘ P t) B (μ*p) x := by
  obtain ⟨X,f,k,l,e⟩ := localize d.testing_open (d.compact_transition.image (P t).continuous)
    h.image_transition (d.cover h) z
  have a : TestOn (P t '' (E \ D)) X := fun _ _ => f.contDiffAt
  have j : ContDiff ℝ 1 (X ∘ P t) := f.comp h.at_time
  obtain ⟨r,w⟩ := h.int s (h.pull_test z) μ p ρ γ
  obtain ⟨m,n⟩ := h.int s (h.pull_test a) μ p ρ γ
  apply sub_eq_zero.mp
  rw [h.pull_work s z,← integral_sub r w]
  simp_rw [h.difference d.smooth.continuous e]
  rw [integral_sub m n,← h.pull_work s a,work_restrict (d.cover h) l,b X f k l,
    equilibrium_zero s j (pull_support (l.trans (d.cover h))),sub_self]

theorem Slice.core_work (h : Slice φ c P t) (d : Cut φ D E) (s : Side D B)
    (a : TestOn (P t '' D) X) (μ p ρ γ : ℝ) :
    (∫ x in P t '' D, spatialWork B P μ p ρ γ t X x) =
      ∫ x in D, first (X ∘ P t) B (μ*p) x := by
  rw [h.pull_work s a]
  refine setIntegral_congr_fun s.md (fun x hx => h.off_work d.smooth.continuous ?_ _ _ _ _ _ _)
  have e : φ x = 1 := d.core (subset_closure hx)
  intro k
  linarith [k.2]

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
