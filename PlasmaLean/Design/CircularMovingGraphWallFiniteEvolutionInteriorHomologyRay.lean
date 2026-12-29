/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyData

/-! # Velocity and magnetic transport along an affine ray -/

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

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

theorem state_regular (e : 0 < a k t) (b : ContDiffAt ℝ 2 B ((a k t)⁻¹ • x)) :
    ContDiffAt ℝ 2 (Function.uncurry (state k B)) (t,x) := by
  have r : ContDiffAt ℝ 2 (fun z : ℝ × Space => a k z.1) (t,x) :=
    ((a_smooth k).of_le (by simp)).contDiffAt.comp _ contDiffAt_fst
  have j := r.inv e.ne'
  have m : ContDiffAt ℝ 2 (Function.uncurry (flux k B)) (t,x) := by
    have l := b.comp (f := fun z : ℝ × Space => (a k z.1)⁻¹ • z.2) (t,x)
      (j.smul contDiffAt_snd)
    exact (j.pow 2).smul l
  apply contDiffAt_pi.mpr
  rintro (_|i|i)
  · exact (j.pow 3).sub contDiffAt_const
  · exact (contDiffAt_piLp 2).mp (radial_smooth e x) i
  exact (contDiffAt_piLp 2).mp m i

def ray (k t : ℝ) (x : Space) (s : ℝ) := a k s • ((a k t)⁻¹ • x)

theorem ray_point (e : 0 < a k t) (x : Space) : ray k t x t = x :=
  smul_inv_smul₀ e.ne' _

theorem ray_rate (k t : ℝ) (x : Space) : HasDerivAt (ray k t x) (radial k t x) t := by
  have d := (a_rate k t).smul_const ((a k t)⁻¹ • x)
  rw [smul_smul,← div_eq_mul_inv] at d
  exact d

theorem state_ray (e : 0 < a k t) (B : Space → Space) (x : Space) :
    (fun s => state k B s (ray k t x s)) =ᶠ[𝓝 t] fun s =>
      MHD.pack ((a k s)⁻¹ ^ 3) (k • ((a k t)⁻¹ • x))
        ((a k s)⁻¹ ^ 2 • B ((a k t)⁻¹ • x)) := by
  filter_upwards [(a_smooth k).continuous.continuousAt.eventually (lt_mem_nhds e)] with s hs
  rw [state,ray,radial_at hs,flux,inv_smul_smul₀ (show 0 < a k s from hs).ne']

/-- Read any one material derivative from an explicit trajectory. -/
theorem ray_component (e : 0 < a k t) (b : ContDiffAt ℝ 2 B ((a k t)⁻¹ • x))
    (i : MHD.Index) {v : ℝ}
    (d : HasDerivAt (fun s => MHD.pack ((a k s)⁻¹ ^ 3) (k • ((a k t)⁻¹ • x))
        ((a k s)⁻¹ ^ 2 • B ((a k t)⁻¹ • x)) i) v t) :
    MHD.jet (state k B) t x (1,radial k t x) i = v := by
  let f := Function.uncurry (state k B)
  have h : DifferentiableAt ℝ f (t,x) := (state_regular e b).differentiableAt (by norm_num)
  have r : HasDerivAt (fun s => state k B s (ray k t x s) i) v t := by
    apply d.congr_of_eventuallyEq
    filter_upwards [state_ray e B x] with s hs using congrFun hs i
  have j : DifferentiableAt ℝ f (t,ray k t x t) := by rw [ray_point e]; exact h
  have g := (differentiableAt_pi.mp j i).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (ray_rate k t x))
  rw [fderiv_apply j,ray_point e] at g
  exact g.unique r

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
