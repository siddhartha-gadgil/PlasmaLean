/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftAmpere

/-! # Arbitrarily small positive energy for vertical motion -/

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

theorem speed_small (C : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ C * ‖rise a‖^2 < ε := by
  have g : Continuous (fun a : ℝ => C * ‖rise a‖^2) := by unfold rise; fun_prop
  have h : C * ‖rise 0‖^2 < ε := by simpa [rise] using p
  exact (eventually_mem_nhdsWithin.and
    ((g.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)))

theorem Slice.core_translate (d : Cut φ D E) {a : ℝ} (h : Slice φ (rise a) P t)
    {x : Space} (k : x ∈ closure D) : P t x = x + rise (t*a) := by
  have e : φ x = 1 := d.core k
  rw [(h.high x (by rw [e]; norm_num)).1,rise_scale]

theorem Slice.core_density (d : Cut φ D E) (h : Slice φ c P t)
    {x : Space} (k : x ∈ closure D) : density (P t) (P t x) = 1 := by
  have e : φ x = 1 := d.core k
  have j : x ∉ transition φ := fun l => by linarith [l.2]
  have g : fderiv ℝ (P t) x = ContinuousLinearMap.id ℝ Space := (h.rigid d.smooth.continuous j).1
  rw [density,(P t).symm_apply_apply,g]
  simp [ContinuousLinearMap.det]

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
