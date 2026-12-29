/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWorkTrace

/-! # An oriented material flow is a chart fixing the exterior vacuum -/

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

variable {W : Set Space}

theorem Slice.chart (h : Slice φ c P t) (d : Cut φ D E) (w : E ⊆ W) :
    Chart W (displacement P t) (P t) := by
  have a : ContDiff ℝ 2 (P t) := h.regular.comp (contDiff_const.prodMk contDiff_id)
  have b : ContDiff ℝ 2 (P t).symm := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    simpa only [Homeomorph.apply_symm_apply] using
      smooth_inverse h.regular (h.positive ((P t).symm x))
  have k : EqOn (P t) id Wᶜ := fun _ hx => h.still d (fun e => hx (w e))
  have j (x) : (fderiv ℝ (P t) x).det = pathJac (displacement P t) 1 x := by
    rw [pathJac,one_smul,show displacement P t = ⇑(P t) - id from rfl,
      fderiv_sub (a.differentiable (by norm_num) x) differentiableAt_id,fderiv_id,
      add_sub_cancel]
  refine ⟨fun x => (add_sub_cancel x (P t x)).symm,a,b,j,?_,k,?_⟩
  · intro x
    rw [← j]
    exact h.positive x
  exact compl_injective (by rw [← image_compl_eq (P t).bijective,k.image_eq,image_id])

theorem Slice.gap_field (h : Slice φ c P t) (d : Cut φ D E) (x : Space)
    (hx : x ∉ E) : pushField (P t) B x = B x := by
  have a : (P t).symm x = x := (P t).symm_apply_eq.mpr (h.still d hx).symm
  have b : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun u => hx (d.shell u))
  have eq := h.low_eq d.smooth.continuous (x := x) (by rw [b]; norm_num)
  rw [pushField,a,eq.fderiv_eq,fderiv_id]
  simp [ContinuousLinearMap.det]

/-- No change of flux class, even though this chart is a moving
plasma flow on the other side of the outer sheet. -/
theorem Slice.static (h : Slice φ c P t) (d : Cut φ D E) (m : MeasurableSet (W \ E))
    (s : Gap.Static (W \ E) B (Homeomorph.refl _) B) :
    Gap.Static (W \ E) B (P t) B := by
  have b := s.flux
  have r := s.orth
  simp only [Allowed, Rest.transport, Homeomorph.refl_apply, image_id] at b r
  constructor
  · rw [Allowed,h.fixed_gap d]
    refine ⟨b.1,?_⟩
    intro L _
    apply setIntegral_congr_fun m
    intro x hx
    simp only [h.gap_field d x hx.2]
  rw [h.fixed_gap d]
  exact r

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
