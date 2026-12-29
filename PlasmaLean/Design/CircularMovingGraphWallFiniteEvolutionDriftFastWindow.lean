/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftMagneticSolution
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformRange

/-! # Uniform material control for a short time after each launch -/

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

variable {h β : ℝ}

variable {ε : ℝ}

/-- Smallness on the compact transition set follows from continuity
of the material maps. No uniform size of a time derivative is needed. -/
theorem Cut.window (d : Cut φ D E) (s : Side (E \ D) B) (r : Regular P)
    (e : P 0 = Homeomorph.refl _) (p : 0 < ε) (w : ∀ x, ‖Material.velocity P 0 x‖ < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ transition φ, ‖Material.velocity P t x‖ < ε ∧
      |(J P t x)⁻¹-1| < ε ∧ ‖materialField P B t x - B x‖ < ε := by
  let A := {z : ℝ × Space | ‖Material.velocity P z.1 z.2‖ < ε ∧
    |(J P z.1 z.2)⁻¹-1| < ε ∧ ‖materialField P B z.1 z.2 - B z.2‖ < ε}
  have q : ({0} : Set ℝ) ×ˢ transition φ ⊆ interior A := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    have a : x ∈ band φ (1/8) (7/8) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    obtain ⟨V,o,i,g⟩ := s.ext
    have u := g.contDiffAt (o.mem_nhds (i (subset_closure (d.in_shell a))))
    have l : J P 0 x = 1 := by simp [J,F,e,Homeomorph.refl,ContinuousLinearMap.det]
    have j : Function.uncurry (J P) (0,x) ≠ 0 := by
      change J P 0 x ≠ 0
      exact l.trans_ne one_ne_zero
    have b : materialField P B 0 x = B x := by
      rw [materialField,l,inv_one,one_smul,F,e,Homeomorph.refl_apply,fderiv_id]
      rfl
    have z : ContinuousAt (fun y : ℝ × Space => |(J P y.1 y.2)⁻¹-1|) (0,x) :=
      (((smooth_J r).continuous.continuousAt.inv₀ j).sub continuousAt_const).abs
    have m : ContinuousAt (fun y : ℝ × Space => ‖materialField P B y.1 y.2 - B y.2‖) (0,x) :=
      ((field_smooth r e u).continuousAt.sub (u.continuousAt.comp continuousAt_snd)).norm
    apply mem_interior_iff_mem_nhds.mpr
    have s := (smooth_velocity r).continuous.norm.tendsto (0,x)
    have z₀ : |(J P 0 x)⁻¹-1| < ε := by simpa [l] using p
    have m₀ : ‖materialField P B 0 x - B x‖ < ε := by simpa [b] using p
    filter_upwards [s (gt_mem_nhds (w x)),z (gt_mem_nhds z₀),m (gt_mem_nhds m₀)]
      with y i j k
    exact ⟨i,j,k⟩
  obtain ⟨V,K,o,_,i,j,k⟩ :=
    generalized_tube_lemma isCompact_singleton d.compact_transition isOpen_interior q
  filter_upwards [o.mem_nhds (i (mem_singleton _))] with t ht x hx
  exact interior_subset (k (show (t,x) ∈ V ×ˢ K from ⟨ht,j hx⟩))

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
