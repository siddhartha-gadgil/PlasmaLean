/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformJoin

/-! # Reading speed and material fields from the shell layer -/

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

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

open Hyperbolic Interior

variable {Z : ℝ → Profile MHD.Index} {ε : ℝ}

/-- A uniform bound for the seven physical coordinates in the layer. -/
def Near (φ : Space → ℝ) (B : Space → Space) (Z : ℝ → Profile MHD.Index)
    (I : Set ℝ) (ε : ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ band φ (1/8) (7/8), ∀ i, |Z t x i - MHD.quiet B t x i| ≤ ε

private theorem coord (e : 0 ≤ ε) {x : Space} (h : ∀ i, |x i| ≤ ε) : ‖x‖ ≤ 2*ε := by
  have a (i) : ‖x i‖^2 ≤ ε^2 := pow_le_pow_left₀ (abs_nonneg _) (h i) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  nlinarith only [a 0,a 1,a 2,sq_nonneg ε]

theorem Near.read (z : Near φ B Z I ε) (e : 0 ≤ ε) (ht : t ∈ I)
    (hx : x ∈ band φ (1/8) (7/8)) :
    ‖MHD.U Z t x‖ ≤ 2*ε ∧ |MHD.N Z t x - 1| ≤ ε ∧ ‖MHD.G Z t x - B x‖ ≤ 2*ε := by
  have h := z t ht x hx
  refine ⟨coord e (fun i => ?_),?_,coord e (fun i => h (MHD.mag i))⟩
  · have j : |Z t x (MHD.vel i) - 0| ≤ ε := h (MHD.vel i)
    rw [sub_zero] at j
    exact j
  have j : |Z t x MHD.den - (1-1)| ≤ ε := h MHD.den
  rw [sub_self,sub_zero] at j
  rw [MHD.N,MHD.number,add_sub_cancel_left]
  exact j

theorem Realization.speed (h : Realization φ c I B P (MHD.N Z) (MHD.U Z) (MHD.G Z))
    (z : Near φ B Z I ε) (a : ‖c‖ ≤ ε) (ht : t ∈ I) (x : Space) :
    ‖Material.velocity P t x‖ ≤ 2*ε := by
  have e := (norm_nonneg _).trans a
  rw [h.velocity t ht]
  exact joined_le (by linarith) (fun _ hx => (z.read e ht hx).1) _

theorem Slice.unchanged (d : Cut φ D E) (h : Slice φ c P t)
    (k : x ∉ transition φ) (B : Space → Space) :
    density (P t) (P t x) = 1 ∧ pushField (P t) B (P t x) = B x := by
  have r := (h.rigid d.smooth.continuous k).1
  simp only [density,pushField,Homeomorph.symm_apply_apply]
  rw [show fderiv ℝ (P t) x = ContinuousLinearMap.id ℝ _ from r]
  simp [ContinuousLinearMap.det]

theorem testing_sub (φ : Space → ℝ) : testing φ ⊆ band φ (1/8) (7/8) :=
  fun _ h => ⟨by linarith only [h.1],by linarith only [h.2]⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
