/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteSide

/-! # Integration of the finite energy lower bound -/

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

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

variable {n : Space → ℝ}

theorem surface_integral (s : Side D B) (m : Mass D γ n)
    (u : NullFlux D U) (work : (∫ x in D, ⟪U x,B x⟫) = 0)
    (cv : ContDiff ℝ 2 V) (p : ℝ) :
    IntegrableOn (surface V B U n p γ) D ∧
    (∫ x in D, surface V B U n p γ x) = 2*firstIntegral D V B p + residual D V B p := by
  have c₁ : ContDiff ℝ 1 V := cv.of_le (by norm_num)
  have c : ContinuousOn (second V B p) (closure D) := by
    have d := (cv.continuous_fderiv (by norm_num)).continuousOn (s:=closure D)
    have t : ContinuousOn (transport V B) (closure D) :=
      (d.clm_apply s.cont).sub ((div_smooth cv).continuous.continuousOn.smul s.cont)
    have e : ContinuousOn (total B p) (closure D) :=
      ((s.cont.inner s.cont).div_const _).add continuousOn_const
    exact (t.norm.pow 2).sub (e.mul (jacSecond_cont cv).continuousOn)
  obtain ⟨ip,z⟩ := u.pairings s c₁ work
  have i₁ := (side_int s (first_cont cv s.cont p)).const_mul 2
  have i₂ := side_int s c
  have i₃ := square_int (frozen_mem s c₁)
  have i₄ := (m.mem.sub (side_const s 1)).const_mul (2*p*γ/(γ-1))
  have i := i₁.add (i₂.sub i₃)
  have r := i.add (ip.const_mul 2)
  refine ⟨r.add i₄,?_⟩
  unfold surface
  erw [integral_add r i₄,integral_add i (ip.const_mul 2),integral_add i₁ (i₂.sub i₃),
    integral_sub i₂ i₃,integral_const_mul,integral_const_mul,integral_const_mul,
    m.conserved,z,mul_zero,mul_zero,add_zero,add_zero]
  rfl

def excess (D : Set Space) (V B U : Space → Space) (n : Space → ℝ) (p γ : ℝ) :=
  (∫ x in D, stored V B U n p γ x) - ∫ x in D, initial B p γ x

theorem region (s : Side D B) (m : Mass D γ n)
    (u : NullFlux D U) (work : (∫ x in D, ⟪U x,B x⟫) = 0)
    (cv : ContDiff ℝ 2 V) (a : Size V h) (j : ∀ x, 0 < pathJac V 1 x)
    (k : 0 ≤ K) (l : h ≤ 1) (tiny : 2*(2+K)*h ≤ 1/4)
    (t : Uniform D B p K) (pg : 1 < γ) :
    2*firstIntegral D V B p + residual D V B p +
      3/4*Load.energy D (response V B U) + (∫ x in D, compression V n p γ x) -
      volume.real D * (cubic K*h^3) ≤ excess D V B U n p γ := by
  obtain ⟨i,e⟩ := surface_integral s m u work cv p
  have r : MemLp (response V B U) 2 (volume.restrict D) :=
    u.mem.add (frozen_mem s (cv.of_le (by norm_num)))
  have i₂ := (square_int r).const_mul (3/4:ℝ)
  have i₃ := compression_int s m cv j p
  have i₄ := side_const s (cubic K*h^3)
  have i₅ := stored_int s m cv a u (fun x _ => j x) p
  have i₆ := initial_int s p γ
  unfold excess Load.energy
  erw [← e,← integral_sub i₅ i₆,← integral_const_mul,
    ← smul_eq_mul (volume.real D) (cubic K*h^3),← setIntegral_const,← integral_add i i₂,← integral_add (i.add i₂) i₃,
    ← integral_sub ((i.add i₂).add i₃) i₄]
  exact setIntegral_mono_on (((i.add i₂).add i₃).sub i₄) (i₅.sub i₆) s.md fun _ hx =>
    side_small s cv a k l tiny t pg U n hx

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
