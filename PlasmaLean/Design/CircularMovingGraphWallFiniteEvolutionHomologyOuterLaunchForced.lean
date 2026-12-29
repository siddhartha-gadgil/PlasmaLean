/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchUnique

/-! # The normal strain is determined by the trace of the velocity -/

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
variable {E : Submodule ℝ (Plane → ℝ)} {f₀ g₀ w : Plane → ℝ}
variable {d : ℝ × Space}


def divergenceShift (Ψ : Space ≃ₜ Space) (o : CurvedFace) (X Y : Space → Space)
    (z : Plane) :=
  fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z)

theorem shift_continuous (a : RegularMove Ψ) (o : CurvedFace)
    (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 Y) :
    FaceRegular o 0 (divergenceShift Ψ o X Y) := by
  have f {V : Space → Space} (e : ContDiff ℝ 1 V) : Continuous (fieldDiv V) := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).continuous.comp (e.continuous_fderiv one_ne_zero)
  refine ⟨contDiff_zero.mpr (((f b).sub (f c)).comp (a.point_smooth o).continuous),?_⟩
  intro y z e
  dsimp only [divergenceShift,movedPoint]
  rw [e]

theorem shift_regular (a : RegularMove Ψ) (o : CurvedFace)
    (b : ContDiff ℝ 2 X) (c : ContDiff ℝ 2 Y) :
    FaceRegular o 1 (divergenceShift Ψ o X Y) := by
  refine ⟨((div_smooth b).sub (div_smooth c)).comp ((a.point_smooth o).of_le (by norm_num)),?_⟩
  intro y z e
  dsimp only [divergenceShift,movedPoint]
  rw [e]

include u

theorem forced_shift (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 Y)
    (h : EqOn (Material.velocity m.shell 0) Y (range (Forms.torusMap v.S v.w))) :
    Represents u Y γ (divergenceShift Ψ o (Material.velocity m.shell 0) Y) := by
  have b := vel_reg w.motion.shell
  have d : ContDiff ℝ 1 Y := c.of_le (by norm_num)
  have s := shift_continuous u.reg o b d
  exact (polarized_shift u b d h s.1.continuous (fun _ => rfl) γ).mp
    (polarized_of_lift u w hn z n c (trace_agrees u h).symm)

theorem unique_shift (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y)
    (h : EqOn (Material.velocity m.shell 0) Y (range (Forms.torusMap v.S v.w))) :
    ∃! f, FaceRegular o 0 f ∧ Represents u Y γ f := by
  have f := shift_continuous u.reg o (vel_reg w.motion.shell) (c.of_le (by norm_num))
  have b := forced_shift u w hn z n c h
  exact ⟨_,⟨f,b⟩,fun _ e => Represents.unique u k e.1 f e.2 b⟩

theorem regular_necessary (b : ContDiff ℝ 2 X) (c : ContDiff ℝ 2 Y)
    (h : EqOn X Y (range (Forms.torusMap v.S v.w))) (p : Polarized u X γ) :
    FaceRegular o 1 (divergenceShift Ψ o X Y) ∧
      Represents u Y γ (divergenceShift Ψ o X Y) := by
  have d := shift_regular u.reg o b c
  exact ⟨d,(polarized_shift u (b.of_le (by norm_num)) (c.of_le (by norm_num)) h
    d.1.continuous (fun _ => rfl) γ).mp p⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
