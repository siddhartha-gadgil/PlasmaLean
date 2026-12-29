/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdData

/-! # The independent tangential compatibility of ballistic material labels -/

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

namespace Third

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}
variable {B : Space → Space} {c e : Space}


theorem no_acceleration (b : Prepared u Ω γ R Q S P d) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, acceleration S t (movedPoint Ψ o z) = 0 := by
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, S t (movedPoint Ψ o z) =
      movedPoint Ψ o z + t • Material.velocity R 0 (movedPoint Ψ o z) := by
    filter_upwards [b.matching,b.straight.linearClock] with t k j z
    exact (k.values z).trans (j _)
  have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, Material.velocity S t (movedPoint Ψ o z) =
      Material.velocity R 0 (movedPoint Ψ o z) := by
    filter_upwards [Eventually.eventually_nhds h] with t r z
    let x := movedPoint Ψ o z
    let y := Material.velocity R 0 x
    have j : HasDerivAt (fun s => x + s • y) y t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const y).const_add x)
    exact (j.congr_of_eventuallyEq (r.mono fun _ i => i z)).deriv
  filter_upwards [Eventually.eventually_nhds e] with t k z
  exact ((hasDerivAt_const t (Material.velocity R 0 (movedPoint Ψ o z))).congr_of_eventuallyEq
    (k.mono fun _ i => i z)).deriv

/-- These conditions involve only R, d and P. They test every finite
projection and any bulk correction preserving the boundary data. -/
def Quiet (u : WallData v H μ p q b i o U J D W Ψ C) (R : ℝ → Space ≃ₜ Space)
    (d P : ℝ → Plane → ℝ) (t : ℝ) :=
  (∀ z e, drive u R d P z e t = 0) ∧ ∀ z, fderiv ℝ (d t) z (angle u z) = 0

include u

theorem necessary (k : Prepared u Ω γ R Q S P d) (p : 0 < μ*q) (g : 0 < γ)
    (r : ∀ᶠ t in 𝓝[>] (0:ℝ), PiolaBalance (OpenShell v) v.G S μ q σ γ t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Quiet u R d P t := by
  filter_upwards [r,k.matching.filter_mono nhdsWithin_le_nhds,
    (k.pressure u g).filter_mono nhdsWithin_le_nhds,
    (no_acceleration u k).filter_mono nhdsWithin_le_nhds] with t ht a c w
  refine ⟨fun z e => ?_,fun z => density_rest u a ht p g (w z)⟩
  rw [← prescribed u a c ht,w z,inner_zero_right,mul_zero]

theorem solution_test (k : Prepared u Ω γ R Q S P d) (p₀ : 0 < μ*q) (g : 0 < γ)
    (m : Solution v H W μ p q ρ σ γ (moving S) I) (n : I ∈ 𝓝[>] (0:ℝ)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Quiet u R d P t := by
  apply necessary u (σ:=σ) k p₀ g
  filter_upwards [n,k.matching.filter_mono nhdsWithin_le_nhds] with t ht b
  exact (b.equations u ρ σ).mp (m.equations t ht)

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
