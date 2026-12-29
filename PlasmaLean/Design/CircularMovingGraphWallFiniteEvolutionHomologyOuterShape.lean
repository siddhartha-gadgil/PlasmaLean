/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterVacuumPower

/-! # Surface image data with arbitrary tangential slip -/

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


def Shape (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ) (d : ℝ × Space) :=
  m.gap t '' frontier (core v.S v.w) = move d '' frontier (core v.S v.w)

variable (a : Outer.Affine.Comparison (core v.S v.w) W R φ f N)
include a

theorem follows (h : ∀ t ∈ I, Shape v m t (f t)) : Follows v W m I R := by
  refine ⟨a.regular,fun t => a.motion.chart _ (mem_univ t),a.base,?_⟩
  intro t ht
  rw [h t ht]
  exact EqOn.image_eq fun _ hx => (a.applied t (frontier_subset_closure hx)).symm

theorem gradient (t : ℝ) (b : x ∈ closure (core v.S v.w)) :
    Material.F R t x = (1+(f t).1) • ContinuousLinearMap.id ℝ Space := by
  have c : ContDiff ℝ 2 (R t) := (a.charts t).smooth
  have e : EqOn (Material.F R t) (fun _ => (1+(f t).1) • ContinuousLinearMap.id ℝ Space)
      (core v.S v.w) := by
    intro y hy
    have k : ⇑(R t) =ᶠ[𝓝 y] move (f t) := by
      filter_upwards [v.dom.oo.mem_nhds hy] with z hz
      exact a.applied t (subset_closure hz)
    exact k.fderiv_eq.trans (move_derivative _ _).fderiv
  exact e.closure (c.continuous_fderiv (by norm_num)) continuous_const b

theorem cofactor (t : ℝ) (b : x ∈ closure (core v.S v.w)) (V : Space → Space) :
    fluxPull (R t) V x = (1+(f t).1)^2 • V (move (f t) x) := by
  have e := gradient a t b
  unfold Material.F at e
  have j : (fderiv ℝ (R t) x).det = (1+(f t).1)^3 := by
    rw [e]
    change LinearMap.det ((1+(f t).1) • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
    simp [Space]
  rw [fluxPull,j,e,inverse_stretch (a.scale t),a.applied _ b]
  change (1+(f t).1)^3 • ((1+(f t).1)⁻¹ • V (move (f t) x)) = _
  rw [smul_smul,show (1+(f t).1)^3 * (1+(f t).1)⁻¹ = (1+(f t).1)^2 by
    have h := a.scale t
    field_simp]

include u in
theorem physical (t : ℝ) (P : Space → ℝ) :
    movedFlux Ψ o (fluxPull (R t) ((-P) • spatialVelocity R t)) =
      ∫ y, (-(1+(f t).1)^2 * P (move (f t) (movedPoint Ψ o y))) *
        areaRate Ψ o (Material.velocity R t) y ∂cellMeasure := by
  rw [flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  have i := frontier_subset_closure ((Faces.last u).subset (mem_range_self y))
  rw [areaRate,areaRate,u.last,cofactor a t i,Pi.smul_apply',Pi.neg_apply,
    ← a.applied t i,spatialVelocity,Function.comp_apply,Homeomorph.symm_apply_apply,
    real_inner_smul_left,real_inner_smul_left]
  ring

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
