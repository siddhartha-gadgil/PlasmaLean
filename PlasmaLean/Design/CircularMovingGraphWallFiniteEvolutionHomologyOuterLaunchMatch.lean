/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchModes

/-! # Representation of finite collections of vacuum tests by normal strains -/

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


def strainWeight (_u : WallData v H μ p q b i o U J D W Ψ C) (γ : ℝ) (y : Plane) :=
  movedArea Ψ o y * (‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)

def pressureLabel (_u : WallData v H μ p q b i o U J D W Ψ C)
    (X : Space → Space) (γ : ℝ) (y : Plane) :=
  -pressureRate v.G X 0 (μ*q) γ (movedPoint Ψ o y)

def shapeDual (u : WallData v H μ p q b i o U J D W Ψ C)
    (s : E ≤ speeds Ψ o) (c : ContDiff ℝ 2 Y) : Module.Dual ℝ E where
  toFun g := form u (trace Ψ o Y) g
  map_add' := by
    rintro ⟨_,h⟩ ⟨_,j⟩
    obtain ⟨_,d,rfl⟩ := speed_lift (s h)
    obtain ⟨_,e,rfl⟩ := speed_lift (s j)
    exact form_add u c d e
  map_smul' := by
    rintro r ⟨_,h⟩
    obtain ⟨_,d,rfl⟩ := speed_lift (s h)
    exact form_smul u c d r

include u

theorem weight_cont (γ : ℝ) : Continuous (strainWeight u γ) := by
  have g : Continuous (v.G ∘ movedPoint Ψ o) := continuous_iff_continuousAt.mpr fun x =>
    (field_smooth u x).continuousAt.comp (u.reg.point_smooth o).continuous.continuousAt
  exact (u.reg.area_smooth o).continuous.mul ((g.norm.pow 2).add continuous_const)

theorem pressure_cont (c : ContDiff ℝ 1 X) (γ : ℝ) :
    Continuous (pressureLabel u X γ) := by
  have f : Continuous (fieldDiv X) := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).continuous.comp (c.continuous_fderiv one_ne_zero)
  apply continuous_iff_continuousAt.mpr
  intro y
  have k := field_smooth u y
  have d := k.continuousAt_fderiv one_ne_zero
  have a := (c.continuous_fderiv one_ne_zero).continuousAt (x:=movedPoint Ψ o y)
  have r := k.continuousAt
  have i : ContinuousAt (pressureRate v.G X 0 (μ*q) γ) (movedPoint Ψ o y) :=
    (r.inner ((a.clm_apply r).add (d.clm_apply
      (continuousAt_const.sub c.continuous.continuousAt)))).sub
      (((r.norm.pow 2).add continuousAt_const).mul f.continuousAt)
  exact (i.comp (u.reg.point_smooth o).continuous.continuousAt).neg

theorem weight_pos (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (f : Plane → ℝ) (h : f ∈ speeds Ψ o) (n : f ≠ 0) :
    0 < pairingOn (strainWeight u γ) f f := by
  obtain ⟨Y,c,rfl⟩ := speed_lift h
  have b := budget_pos u.reg c.continuous n
  have a := leverage_pos u c.continuous b k
  apply a.trans_eq
  apply integral_congr_ae
  filter_upwards with y
  rw [strainWeight,leverage]
  ring

def pressureDual (u : WallData v H μ p q b i o U J D W Ψ C)
    (s : E ≤ speeds Ψ o) (c : ContDiff ℝ 1 Y) (γ : ℝ) : Module.Dual ℝ E :=
  pairingDual u.reg s (u.reg.area_smooth o).continuous (pressure_cont u c γ)

/-- A single strain profile in E can make the derivative of the
exterior balance attain any requested linear defect on E. -/
theorem match_modes (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (c : ContDiff ℝ 2 Y) (s : E ≤ speeds Ψ o) [FiniteDimensional ℝ E]
    (L : Module.Dual ℝ E) :
    ∃ f ∈ E, ∀ g, ∀ e : g ∈ E, pairingOn (strainWeight u γ) f g =
      form u (trace Ψ o Y) g - surfaceRate Ψ o v.G Y g (μ*q) γ + L ⟨g,e⟩ := by
  exact matching u.reg s (weight_cont u γ) (weight_pos u k)
    (shapeDual u s c - pressureDual u s (c.of_le (by norm_num)) γ + L)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
