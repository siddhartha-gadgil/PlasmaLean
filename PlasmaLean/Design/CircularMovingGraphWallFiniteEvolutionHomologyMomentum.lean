/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyTrace

/-! # Weak momentum for an expanding pressure sheet -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

include u

theorem pull_to_rest {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (h : Slice φ k P t)
    {X Z L : Space → Space} (w : Test v W (paths P) t X Z L) :
    Test v W rest t (adjust φ (a k t) (X ∘ P t))
      (adjust φ (a k t) (Z ∘ P t)) L := by
  have k : range (torusMap v.R v.z) ⊆ closure (core v.R v.z) := by
    rw [Faces.first u]
    exact frontier_subset_closure
  have r : range (torusMap v.S v.w) ⊆ (core v.S v.w)ᶜ :=
    fun _ a b => pathComponentIn_subset b a
  refine ⟨?_,?_,?_,h.first_test d k w.firstTrace,h.last_test d r w.lastTrace,w.wall⟩
  · simpa only [rest,Homeomorph.refl_apply,image_id] using h.test d w.inner
  · simpa only [rest,Homeomorph.refl_apply,image_id] using h.test d w.shell
  have z := w.gap
  simp only [paths,h.fixed_gap d] at z
  simpa only [rest,Homeomorph.refl_apply,image_id] using z

/-- Both virtual velocities are pulled back independently across the
moving contact. Only the normal traces have to agree. -/
theorem momentum (ρ σ : ℝ) {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    (d : Cut φ (core v.R v.z) (core v.S v.w)) (h : Slice φ k P t)
    (B : Balance (Drift.testing φ) v.G P μ q σ (4/3) t) :
    Momentum v W μ p q ρ σ (4/3) (paths P) t (H+v.correction.Y) := by
  intro X Z L w
  have eq := Rest.momentum u ρ σ (4/3) t _ _ L (Homology.pull_to_rest u d h w)
  rw [show rest.shell = rest.inner from rfl,Rest.work,Rest.work] at eq
  simp only [paths,h.fixed_gap d]
  rw [h.core_work d (inner_side v) w.inner,h.shell_work d (middle_side u) w.shell B]
  simpa only [rest,Homeomorph.refl_apply,image_id] using eq

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
