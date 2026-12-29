/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterMoment

/-! # Boundary transport for a fixed scalar probe -/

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


include u

theorem moment_rate (a : Regular R) (p : Oriented R t (core v.S v.w)) (c : ContDiff ℝ 1 φ) :
    HasDerivAt (moment (core v.S v.w) R φ)
      (-movedFlux Ψ o (fluxPull (R t) (φ • spatialVelocity R t))) t := by
  let E := core v.S v.w
  have f : MeasurableSet E := v.dom.oo.measurableSet
  have inst : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact
      (measure_mono subset_closure).trans_lt v.dom.co.measure_lt_top⟩
  have v₀ : ∀ᵐ x ∂volume.restrict E, x ∈ closure E :=
    (ae_restrict_mem f).mono fun _ hx => subset_closure hx
  have h := (parametric (t:=t) (Y:=densityAt R φ) v.dom.co v₀
    (fun _ _ => (density_smooth a c).contDiffAt)).1
  let V := φ • spatialVelocity R t
  let Ω := {y | ContDiffAt ℝ 1 V y}
  have o₁ : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 1 V x from hx).eventually (by norm_num)
  have e : R t '' closure E ⊆ Ω := by
    rintro _ ⟨x,hx,rfl⟩
    have z := (smooth_inverse a (p _ hx)).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
    have k : ContDiff ℝ 1 (Material.velocity R t) :=
      (smooth_velocity a).comp (contDiff_const.prodMk contDiff_id)
    exact c.contDiffAt.smul (k.contDiffAt.comp _ z)
  have j : ContDiffOn ℝ 1 V Ω := fun x hx =>
    (show ContDiffAt ℝ 1 V x from hx).contDiffWithinAt
  obtain ⟨X,r,_,b⟩ := cut_regular (v.dom.co.image (R t).continuous) o₁ e (by norm_num) j
  have i : EqOn X V (R t '' range (movedPoint Ψ o)) := by
    rw [u.last]
    exact fun _ hx => (b _ (image_mono
      ((Faces.last u).subset.trans frontier_subset_closure) hx)).self_of_nhds
  rw [← pull_eq u.reg i,← full_gauss u a p r,← moment_eq f a p]
  have y : moment E R (fieldDiv X) t = ∫ x in E, dt (densityAt R φ) t x := by
    apply setIntegral_congr_fun f
    intro x hx
    have k := (b _ (mem_image_of_mem (R t) (subset_closure hx))).fderiv_eq (𝕜:=ℝ)
    rw [density_rate a c (p _ (subset_closure hx)),densityAt,fieldDiv,k]
    rfl
  rw [y]
  exact h

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
