/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyExtend

/-! # Exact radial particle paths across an interval -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

/-- Dividing by the scale gives a conserved label. This calculation
uses a velocity law only along the occupied trajectory. -/
theorem scaled_stationary (r : Regular P) (p : 0 < a k t)
    (v : Material.velocity P t x = radial k t (P t x)) :
    HasDerivAt (fun s => (a k s)⁻¹ • P s x) 0 t := by
  have g := rate_R r t x
  rw [v,radial] at g
  have j := ((a_rate k t).inv p.ne').smul g
  rw [Pi.inv_apply,smul_smul,← add_smul,
    show (a k t)⁻¹ * (k/a k t) + -k / (a k t)^2 = 0 by field_simp; ring,zero_smul] at j
  exact j

theorem scaled_path (r : Regular P) (e : P 0 = Homeomorph.refl _) (m : Convex ℝ I)
    (z : 0 ∈ I) (p : ∀ t ∈ I, 0 < a k t)
    (w : ∀ s ∈ I, Material.velocity P s x = radial k s (P s x))
    (ht : t ∈ I) : P t x = a k t • x := by
  have y := equal_of_stationary (z := fun s => (a k s)⁻¹ • P s x) m ht z
    (fun s hs => scaled_stationary r (p s hs) (w s hs))
  rw [a_initial,inv_one,one_smul,e,Homeomorph.refl_apply,id_eq] at y
  exact (smul_inv_smul₀ (p t ht).ne' _).symm.trans (congrArg (fun b => a k t • b) y)

theorem radial_particle (r : Regular P) (e : P 0 = Homeomorph.refl _) (m : Convex ℝ I)
    (z : 0 ∈ I) (p : ∀ t ∈ I, 0 < a k t)
    (w : ∀ s ∈ I, Material.velocity P s x = radial k s (P s x))
    (d : UniqueDiffOn ℝ I) (ht : t ∈ I) :
    P t x = a k t • x ∧ Material.acceleration P t x = 0 := by
  have b (s) (hs : s ∈ I) : Material.velocity P s x = k • x := by
    rw [w s hs,scaled_path r e m z p w hs,radial_at (p s hs)]
  exact ⟨scaled_path r e m z p w ht,(Drift.rigid r e m z d ht b).2⟩

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
