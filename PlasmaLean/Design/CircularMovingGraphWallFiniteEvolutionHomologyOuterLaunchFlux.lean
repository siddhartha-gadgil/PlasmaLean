/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSheet

/-! # Work of the physical total pressure less the fixed common pressure -/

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
variable {d : ℝ × Space}


theorem reduced_flux {B : Space → Space} {Q : ℝ → Space ≃ₜ Space} (p γ t : ℝ) (R : ℝ → Space ≃ₜ Space)
    (x : Space) :
    fluxPull (R t) ((-pressure B Q p γ t) • spatialVelocity R t) x =
      loadMap B Q R p γ t x (Material.velocity R t x) -
      p • fluxPull (R t) (spatialVelocity R t) x := by
  rw [fluxPull,fluxPull,Pi.smul_apply',Pi.neg_apply,spatialVelocity,
    Function.comp_apply,Homeomorph.symm_apply_apply]
  change Material.J R t x • (Material.F R t x).inverse
      ((-readout B Q R p γ t x) • Material.velocity R t x) =
    (Material.J R t x * (p - readout B Q R p γ t x)) •
      (Material.F R t x).inverse (Material.velocity R t x) -
    p • Material.J R t x • (Material.F R t x).inverse (Material.velocity R t x)
  rw [map_smul,smul_smul,smul_smul,← sub_smul]
  ring_nf

include u

theorem split (a : Extension (core v.S v.w) W m.shell V R)
    (γ : ℝ) (l : ∀ x ∈ range (Forms.torusMap v.S v.w),
      ContinuousAt (loadMap v.G m.shell R (μ*q) γ t) x) :
    movedFlux Ψ o (fluxPull (R t) ((-pressure v.G m.shell (μ*q) γ t) • spatialVelocity R t)) =
      sheet Ψ o (loadMap v.G m.shell R (μ*q) γ t) (Material.velocity R t) -
        (μ*q) * movedFlux Ψ o (fluxPull (R t) (spatialVelocity R t)) := by
  have g : ContDiff ℝ 1 (Material.velocity R t) :=
    (smooth_velocity a.regular).comp (contDiff_const.prodMk contDiff_id)
  have b : ContDiff ℝ 1 (spatialVelocity R t) := g.comp ((a.charts _).backward.of_le (by norm_num))
  have c : ContDiff ℝ 1 (fluxPull (R t) (spatialVelocity R t)) :=
    contDiff_iff_contDiffAt.mpr fun x => (pull_div a.regular (Gap.positive (a.charts t) x) b).1
  rw [sheet,flux_rate u.reg,flux_rate u.reg,flux_rate u.reg,← integral_const_mul,
    ← integral_sub (sheet_int u l g.continuous) ((area_int u c).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [areaRate,reduced_flux,inner_sub_left,real_inner_smul_left]
  ring

theorem first_flux (l : m.shell 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 1 X) (γ : ℝ) :
    sheet Ψ o (loadMap v.G m.shell R (μ*q) γ 0) X =
      Outer.Affine.power Ψ o v.G rest.shell 0 1 (μ*q) γ X +
        (μ*q) * movedFlux Ψ o X := by
  have k := load_integrable u (Rest.motion v W univ) (mem_univ 0) c 1 γ
  rw [sheet,flux_rate u.reg,Outer.Affine.power,flux_rate u.reg,← integral_const_mul,
    ← integral_add k ((area_int u c).const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  have e (x) : loadMap v.G m.shell R (μ*q) γ 0 x (X x) = -(‖v.G x‖^2 / 2) • X x := by
    rw [first_load l z]
    rfl
  simp only [areaRate,e,real_inner_smul_left,tractionLoad,rest_jac,load,one_pow,
    inv_one,one_rpow]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
