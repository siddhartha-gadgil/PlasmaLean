/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRecoverWindow

/-! # A kinematic identity for an affine image with arbitrary tangential slip -/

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

namespace Slip

open Outer.Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def frame (f : ℝ → ℝ × Space) (j : ∀ t, 0 < 1+(f t).1) (t : ℝ) : Space ≃ₜ Space :=
  (Homeomorph.smulOfNeZero _ (j t).ne').trans (Homeomorph.addRight (f t).2)

theorem frame_regular (c : ContDiff ℝ 2 f) (j : ∀ t, 0 < 1+(f t).1) : Regular (frame f j) :=
  (contDiff_const.add ((c.fst).comp contDiff_fst)).smul contDiff_snd |>.add (c.snd.comp contDiff_fst)

theorem frame_positive (j : ∀ t, 0 < 1+(f t).1) (t : ℝ) (x : Space) :
    0 < Material.J (frame f j) t x := by
  change 0 < (fderiv ℝ (move (f t)) x).det
  rw [(move_derivative (f t) x).fderiv]
  change 0 < LinearMap.det ((1+(f t).1) • (LinearMap.id : Space →ₗ[ℝ] Space))
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  exact pow_pos (j _) _

theorem frame_velocity (c : ContDiff ℝ 2 f) (j : ∀ t, 0 < 1+(f t).1) (t : ℝ) (x : Space) :
    spatialVelocity (frame f j) t (frame f j t x) = Outer.Affine.change (direction f t) x := by
  rw [spatialVelocity,Function.comp_apply,Homeomorph.symm_apply_apply]
  have i := (c.fst.differentiable (by norm_num) t).hasDerivAt
  have b := (c.snd.differentiable (by norm_num) t).hasDerivAt
  exact (((i.const_add 1).smul_const x).add b).deriv

include u

theorem observed_speed (a : MotionOn v W m I) (ht : t ∈ I)
    (d : UniqueDiffWithinAt ℝ I t) (c : ContDiff ℝ 2 f) (j : ∀ t, 0 < 1+(f t).1)
    (h : ∀ s ∈ I, Observed v m s (f s)) (y : Plane) :
    let x := Forms.torusMap v.S v.w y
    ⟪spatialVelocity m.shell t (move (f t) x),movedNormal Ψ o y⟫ =
      ⟪Outer.Affine.change (direction f t) x,movedNormal Ψ o y⟫ := by
  have e (s) (hs : s ∈ I) : m.shell s '' range (movedPoint Ψ o) =
      frame f j s '' range (movedPoint Ψ o) := by
    rw [u.last]
    exact (h _ hs).2
  obtain ⟨z,b⟩ := Faces.joined u.reg u.ref.oo ht d (frame_regular c j) a.shell
    (fun x _ => frame_positive j _ x) e y
  rw [frame_velocity c j,u.last] at b
  have r : ⇑(frame f j t) = move (f t) := rfl
  have s := (v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y).hasFDerivAt
  rw [r,((move_derivative (f t) _).comp y s).fderiv] at b
  dsimp only
  rw [← sub_eq_zero,← inner_sub_left,← b]
  change ⟪(1+(f t).1) • fderiv ℝ (Forms.torusMap v.S v.w) y z,movedNormal Ψ o y⟫ = 0
  rw [real_inner_smul_left,u.reg.tangent_perp o (congrFun u.last) y ⟨z,rfl⟩,mul_zero]

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
