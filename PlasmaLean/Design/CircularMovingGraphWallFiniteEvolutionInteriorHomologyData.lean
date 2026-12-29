/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetTheorem

/-! # A shell layer for homologous motion of a plasma core -/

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

def a (k t : ℝ) := 1+k*t

def radial (k t : ℝ) (x : Space) := (k / a k t) • x

def ramp (φ : Space → ℝ) (k : ℝ) (x : Space) :=
  Real.smoothTransition (3*φ x-1) • (k • x)

def flux (k : ℝ) (B : Space → Space) (t : ℝ) (x : Space) :=
  (a k t)⁻¹ ^ 2 • B ((a k t)⁻¹ • x)

def state (k : ℝ) (B : Space → Space) (t : ℝ) : Profile MHD.Index :=
  fun x => MHD.pack ((a k t)⁻¹ ^ 3) (radial k t x) (flux k B t x)

/-- At the high edge the plasma moves with the affine flow map
x ↦ (1+kt)x. At the low edge it stays at rest. -/
structure Layer (φ : Space → ℝ) (k : ℝ) (I : Set ℝ) (B : Space → Space)
    (μ p ρ γ : ℝ) (N : ℝ → Space → ℝ) (U G : ℝ → Space → Space) : Prop where
  laws : Interior.System (Drift.band φ (1/8) (7/8)) I B μ p ρ γ N U G
  smooth : ∀ t ∈ I, ∀ x ∈ Drift.band φ (1/8) (7/8),
    ContDiffAt ℝ 2 (Function.uncurry U) (t,x)
  low : ∀ t ∈ I, ∀ x ∈ Drift.band φ (1/8) (1/4), U t x = 0
  high : ∀ t ∈ I, ∀ x ∈ Drift.band φ (3/4) (7/8), U t x = radial k t x
  positive : ∀ t ∈ I, 0 < a k t

def EquilibriumLimit (φ : Space → ℝ) (B : Space → Space)
    (Z : ℝ → ℝ → Profile MHD.Index) (τ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ k : ℝ, |k| < δ →
    ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc (-τ) τ, ∀ x ∈ Drift.band φ (1/8) (7/8),
      |Limit.jet (Z k t) i w x - Limit.jet (MHD.quiet B t) i w x| < ε

theorem a_smooth (k : ℝ) : ContDiff ℝ ∞ (a k) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem a_rate (k t : ℝ) : HasDerivAt (a k) k t := by
  have j := ((hasDerivAt_id' t).const_mul k).const_add 1
  rw [mul_one] at j
  exact j

@[simp] theorem a_initial (k : ℝ) : a k 0 = 1 := by simp [a]
@[simp] theorem a_static (t : ℝ) : a 0 t = 1 := by simp [a]

theorem radial_smooth (e : 0 < a k t) (x : Space) :
    ContDiffAt ℝ 2 (Function.uncurry (radial k)) (t,x) := by
  have b : ContDiffAt ℝ 2 (fun z : ℝ × Space => a k z.1) (t,x) :=
    ((a_smooth k).of_le (by simp)).contDiffAt.comp _ contDiffAt_fst
  exact (contDiffAt_const.div b e.ne').smul contDiffAt_snd

theorem radial_at (e : 0 < a k t) (x : Space) : radial k t (a k t • x) = k • x := by
  rw [radial,smul_smul,div_mul_cancel₀ _ e.ne']

theorem ramp_smooth (h : ContDiff ℝ ∞ φ) (k : ℝ) : ContDiff ℝ ∞ (ramp φ k) :=
  ((smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul h).sub contDiff_const)).smul ((contDiff_const (c := k)).smul contDiff_id)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
