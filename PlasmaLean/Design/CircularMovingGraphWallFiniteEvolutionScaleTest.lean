/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleData

/-! # Pulling independent virtual velocities through the two enlarged contacts -/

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

open Material WallVacuum

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

def pull (L : ℝ) (X : Space → Space) (x : Space) := L⁻¹ • X (L • x)

include pl

theorem derivative (X : Space → Space) (x : Space) :
    fderiv ℝ (pull L X) x = fderiv ℝ X (L • x) := by
  change fderiv ℝ (L⁻¹ • (fun y : Space => X (L • y))) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,inv_smul_smul₀ pl.ne']

theorem pull_test (h : TestOn (conjugate pl Φ '' (Dilation.back L ⁻¹' D)) X) :
    TestOn (Φ '' D) (pull L X) := by
  rw [image] at h
  have f : MapsTo (fun x : Space => L • x) (Φ '' D)
      (Dilation.back L ⁻¹' (Φ '' D)) := by
    intro x hx
    simpa only [mem_preimage,Dilation.back,inv_smul_smul₀ pl.ne'] using hx
  intro x hx
  exact (contDiffAt_const (c := L⁻¹)).smul ((h _ (f.closure (by fun_prop) hx)).comp x
    (by fun_prop))

theorem pull_joined {r z : ℝ → ℝ → ℝ}
    (h : Joined (torusMap (L • r) (L • z)) (conjugate pl Φ) X Z) :
    Joined (torusMap r z) Φ (pull L X) (pull L Z) := by
  rw [torusMap_dilate] at h
  intro a
  obtain ⟨d,w⟩ := h a
  have e : conjugate pl Φ ∘ (fun q => L • torusMap r z q) =
      L • (Φ ∘ torusMap r z) := by
    funext q
    simp only [Function.comp_apply,conjugate_apply,Dilation.back,inv_smul_smul₀ pl.ne',
      Pi.smul_apply]
  rw [e,fderiv_const_smul_field,Pi.smul_apply] at w
  change L • (fderiv ℝ (Φ ∘ torusMap r z) a d) = _ at w
  simp only [conjugate_apply,Dilation.back,inv_smul_smul₀ pl.ne'] at w
  refine ⟨d,?_⟩
  rw [pull,pull,← smul_sub,← w,inv_smul_smul₀ pl.ne']

theorem pull_admissible (h : Test L v W (paths pl m) t X Z V) :
    Evolution.Test v W m (L⁻¹*t) (pull L X) (pull L Z) (pull L V) := by
  refine ⟨pull_test pl h.inner,pull_test pl h.shell,pull_test pl h.gap,
    pull_joined pl h.firstTrace,pull_joined pl h.lastTrace,?_⟩
  intro x hx
  have y : L • x ∈ (Dilation.back L ⁻¹' W)ᶜ := by
    simpa only [mem_compl_iff,mem_preimage,Dilation.back,inv_smul_smul₀ pl.ne'] using hx
  rw [pull,h.wall y,Pi.zero_apply,smul_zero,Pi.zero_apply]

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
