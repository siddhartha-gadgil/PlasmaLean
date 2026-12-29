/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAllModes

/-! # Realizing a necessary and sufficient first pressure jet -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


variable {n : ℕ∞ω}

include u

theorem complete_jet (c : ContDiff ℝ 14 V)
    (k : ∀ z, 0 < ‖v.G (movedPoint Ψ o z)‖^2 + μ*q*γ)
    (l : 2 ≤ n) (d : n ≤ 5) (s : ContDiff ℝ n (stretch u V))
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    ∃ f : Plane → ℝ, FaceRegular o n f ∧ Represents u V γ f ∧
      (∀ Y : Space → Space, ContDiff ℝ 1 Y →
        EqOn Y V (range (Forms.torusMap v.S v.w)) →
          (Polarized u Y γ ↔ divergenceShift Ψ o Y V = f)) ∧
      ∃ X, SameTrace v H Ω W μ p q ρ σ γ X V ∧
        divergenceShift Ψ o X V = f ∧ Polarized u X γ ∧ Balanced u X X γ := by
  obtain ⟨f,⟨r,e⟩,_⟩ := all_modes u c k d s
  refine ⟨f,r,e,?_,?_⟩
  · intro Y y w
    have b : ContDiff ℝ 1 V := c.of_le (by norm_num)
    have t := shift_continuous u.reg o y b
    rw [polarized_shift u y b w t.1.continuous (fun _ => rfl)]
    exact ⟨fun q => Represents.unique u k t ⟨r.1.of_le (by simp),r.2⟩ q e,fun q => q.symm ▸ e⟩
  obtain ⟨X,y,j,m,g⟩ := sufficient_jet u (c.of_le (by norm_num)) a h pr ps pg
    ⟨r.1.of_le l,r.2⟩ e
  exact ⟨X,y,funext j,m,g⟩

theorem norm_sq_five : FaceRegular o 5 (fun z => ‖v.G (movedPoint Ψ o z)‖^2) := by
  refine ⟨?_,fun y z e => ?_⟩
  · have t : (fun z => ‖v.G (movedPoint Ψ o z)‖^2) = strainWeight u 0 / movedArea Ψ o := by
      funext z
      simp only [Pi.div_apply,strainWeight,mul_zero,add_zero]
      rw [mul_div_cancel_left₀ _ (u.reg.area_pos o z).ne']
    rw [t]
    exact (weight_five u 0).1.div ((u.reg.area_smooth o).of_le (by norm_num))
      (fun z => (u.reg.area_pos o z).ne')
  dsimp only [movedPoint]
  rw [e]

theorem stretching (c : ContDiff ℝ 14 V) (a : ∀ z,
    Similar (fderiv ℝ V (movedPoint Ψ o z)) (φ (movedPoint Ψ o z))) :
    ContDiff ℝ 5 (stretch u V) := by
  have f : ContDiff ℝ 5 (fun z => φ (movedPoint Ψ o z)) := by
    have e : (fun z => φ (movedPoint Ψ o z)) =
        fun z => TauCeti.traceCLM ℝ Space (fderiv ℝ V (movedPoint Ψ o z))/3 := by
      funext z
      rw [trace_eq_div,(a z).divergence]
      ring
    rw [e]
    exact ((TauCeti.traceCLM ℝ Space).contDiff.comp
      ((c.fderiv_right (by norm_num)).comp ((u.reg.point_smooth o).of_le (by norm_num)))).div_const _
  have w : stretch u V = fun z => φ (movedPoint Ψ o z)*‖v.G (movedPoint Ψ o z)‖^2 := by
    funext z
    dsimp only [stretch]
    rw [real_inner_comm,a z _]
  rw [w]
  exact f.mul (norm_sq_five u).1

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
