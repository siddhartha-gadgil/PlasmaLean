/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyPull

/-! # Replacing the shell variation by an interior test plus equilibrium work -/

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
namespace Homology

open Drift

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.difference (h : Slice φ k P t) (d : Continuous φ)
    (α : ∀ y ∈ P t '' transition φ, X =ᶠ[𝓝 y] Z) (B : Space → Space)
    (μ p ρ : ℝ) (x : Space) :
    piolaWork B P μ p ρ (4/3) t (Z ∘ P t) x - first (adjust φ (a k t) (Z ∘ P t)) B (μ*p) x =
    piolaWork B P μ p ρ (4/3) t (X ∘ P t) x - first (adjust φ (a k t) (X ∘ P t)) B (μ*p) x := by
  by_cases m : x ∈ transition φ
  · have e := (α _ (mem_image_of_mem _ m)).comp_tendsto ((P t).continuous.tendsto x)
    have g : adjust φ (a k t) (X ∘ P t) =ᶠ[𝓝 x] adjust φ (a k t) (Z ∘ P t) := by
      filter_upwards [e] with y hy
      change multiplier φ (a k t) y • (X ∘ P t) y = multiplier φ (a k t) y • (Z ∘ P t) y
      rw [hy]
    simp only [piolaWork,first,fieldDiv,e.fderiv_eq,e.self_of_nhds,g.fderiv_eq]
  rw [h.off_work d m,h.off_work d m,sub_self,sub_self]

theorem Slice.shell_work (h : Slice φ k P t) (d : Cut φ D E) (s : Side (E \ D) B)
    (z : TestOn (P t '' (E \ D)) Z) (b : Balance (testing φ) B P μ p ρ (4/3) t) :
    (∫ x in P t '' (E \ D), spatialWork B P μ p ρ (4/3) t Z x) =
      ∫ x in E \ D, first (adjust φ (a k t) (Z ∘ P t)) B (μ*p) x := by
  obtain ⟨X,f,u,l,e⟩ := localize d.testing_open (d.compact_transition.image (P t).continuous)
    h.image_transition (h.cover d) z
  have α : TestOn (P t '' (E \ D)) X := fun _ _ => f.contDiffAt
  have j : ContDiff ℝ 1 (adjust φ (a k t) (X ∘ P t)) :=
    (multiplier_smooth d _).smul (f.comp h.at_time)
  obtain ⟨r,w⟩ := h.integrals d s z μ p ρ
  obtain ⟨m,n⟩ := h.integrals d s α μ p ρ
  apply sub_eq_zero.mp
  rw [h.pull_work s z,← integral_sub r w]
  simp_rw [h.difference d.smooth.continuous e]
  rw [integral_sub m n,← h.pull_work s α,work_restrict (h.cover d) l,b X f u l,
    equilibrium_zero s j ((adjust_support _ _ _).trans (pull_support (l.trans (h.cover d)))),sub_self]

theorem Slice.core_work (h : Slice φ k P t) (d : Cut φ D E) (s : Side D B)
    (α : TestOn (P t '' D) X) (μ p ρ : ℝ) :
    (∫ x in P t '' D, spatialWork B P μ p ρ (4/3) t X x) =
      ∫ x in D, first (adjust φ (a k t) (X ∘ P t)) B (μ*p) x := by
  rw [h.pull_work s α]
  refine setIntegral_congr_fun s.md (fun x hx => h.off_work d.smooth.continuous ?_ _ _ _ _ _)
  have e : φ x = 1 := d.core (subset_closure hx)
  intro k
  linarith [k.2]

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
