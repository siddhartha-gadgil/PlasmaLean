/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedFourth

/-! # Keeping a larger fraction of the magnetic response -/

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

namespace Reduced

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

variable {n : Space → ℝ}

theorem pointwise (s : Side D B) (cv : ContDiff ℝ 2 V) (a : Size V h)
    (k : 0 ≤ K) (l : h ≤ 1) (tiny : 2*(2+K)*h ≤ 1/8)
    (t : Uniform D B p K) (pg : 1 < γ) (U : Space → Space) (n : Space → ℝ)
    (hx : x ∈ D) :
    surface V B U n p γ x + 7/8*‖response V B U x‖^2 +
      compression V n p γ x - cubic K*h^3 ≤
      stored V B U n p γ x - initial B p γ x := by
  have ph := (norm_nonneg _).trans (a x).1
  have b := t cv a l x hx
  have j : 0 < pathJac V 1 x := by
    linarith only [(abs_le.mp b.jac).1,tiny,ph,mul_nonneg k ph]
  obtain ⟨Ω,op,sub,c⟩ := s.ext
  have db := (c.contDiffAt (op.mem_nhds (sub (subset_closure hx)))).differentiableAt one_ne_zero
  have dv := cv.differentiable (by norm_num) x
  apply le_trans _ (lower U n p pg db dv (s.curl x hx) (s.div x hx) j)
  unfold surface compression
  linarith only [b.error_bound U ph k db dv (s.div x hx),
    mul_le_mul_of_nonneg_right tiny (sq_nonneg ‖response V B U x‖)]

theorem integrated (s : Side D B) (m : Mass D γ n)
    (u : NullFlux D U) (work : (∫ x in D, ⟪U x,B x⟫) = 0)
    (cv : ContDiff ℝ 2 V) (a : Size V h) (j : ∀ x, 0 < pathJac V 1 x)
    (k : 0 ≤ K) (l : h ≤ 1) (tiny : 2*(2+K)*h ≤ 1/8)
    (t : Uniform D B p K) (pg : 1 < γ) :
    2*firstIntegral D V B p + residual D V B p +
      7/8*Load.energy D (response V B U) + (∫ x in D, compression V n p γ x) -
      volume.real D * (cubic K*h^3) ≤ excess D V B U n p γ := by
  obtain ⟨i,e⟩ := surface_integral s m u work cv p
  have r : MemLp (response V B U) 2 (volume.restrict D) :=
    u.mem.add (frozen_mem s (cv.of_le (by norm_num)))
  have i₂ := (square_int r).const_mul (7/8:ℝ)
  have i₃ := compression_int s m cv j p
  have i₄ := side_const s (cubic K*h^3)
  have i₅ := stored_int s m cv a u (fun x _ => j x) p
  have i₆ := initial_int s p γ
  unfold excess Load.energy
  erw [← e,← integral_sub i₅ i₆,← integral_const_mul,
    ← smul_eq_mul (volume.real D) (cubic K*h^3),← setIntegral_const,← integral_add i i₂,← integral_add (i.add i₂) i₃,
    ← integral_sub ((i.add i₂).add i₃) i₄]
  exact setIntegral_mono_on (((i.add i₂).add i₃).sub i₄) (i₅.sub i₆) s.md fun _ hx =>
    pointwise s cv a k l tiny t pg U n hx

end Reduced
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
