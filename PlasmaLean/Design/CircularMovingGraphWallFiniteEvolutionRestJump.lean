/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionRestGauss

/-! # Total pressure cancels the interface work with tangential slip -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}


namespace Rest

variable {X Z L : Space → Space}

private theorem total_at {a b : Space} (pl : 0 < l)
    (h : ‖b‖^2 - ‖a‖^2 = 2*(μ*(p-q)/l^2)) :
    ⟪l • a,l • a⟫/2 + μ*p = ⟪l • b,l • b⟫/2 + μ*q := by
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  have e : l^2 * (‖b‖^2 - ‖a‖^2) = 2*μ*(p-q) := by
    rw [h]
    field_simp
  linarith

/-- Normal traction sees just the total pressure when both magnetic
fields are tangent. Only the normal components of the test must match. -/
theorem joined_flux {E : Map3} {B C : Space → Space} {P Q : ℝ}
    (reg : RegularMove Ψ) (m : movedPoint Ψ i = E)
    (w : Joined E (Homeomorph.refl _) X Z)
    (a : ∀ z, ∃ d, fderiv ℝ E z d = B (E z))
    (b : ∀ z, ∃ d, fderiv ℝ E z d = C (E z))
    (s : ∀ z, total B P (E z) = total C Q (E z)) :
    movedFlux Ψ i (stress X B P) = movedFlux Ψ i (stress Z C Q) := by
  have tx (z) := reg.tangent_perp i (K := E) (congrFun m) z (a z)
  have tz (z) := reg.tangent_perp i (K := E) (congrFun m) z (b z)
  have u (z) : ⟪X (E z),movedNormal Ψ i z⟫ = ⟪Z (E z),movedNormal Ψ i z⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_left]
    exact reg.tangent_perp i (K := E) (congrFun m) z (w z)
  simp only [movedFlux,reg.flux_eq,m]
  apply integral_congr_ae
  filter_upwards with z
  simp only [stress,inner_sub_left,real_inner_smul_left,tx,tz,mul_zero,s,u]

include u

theorem jumps (a : Joined (torusMap v.R v.z) (Homeomorph.refl _) X Z)
    (b : Joined (torusMap v.S v.w) (Homeomorph.refl _) Z L) :
    movedFlux Ψ i (stress X v.F (μ*p)) = movedFlux Ψ i (stress Z v.G (μ*q)) ∧
    movedFlux Ψ o (stress Z v.G (μ*q)) = movedFlux Ψ o (stress L (H+v.correction.Y) 0) := by
  obtain ⟨pl,_,⟨Ω,vac,sub,ej⟩,ji,jo⟩ := u.pressure
  have e (z) : (H+v.correction.Y) (torusMap v.S v.w z) = l • F z := by
    have f (x : ↥K) : jetValue j x = H x := by rw [ej,jetValue_vacuum vac sub]
    have g := v.trace₄ z
    rw [f] at g
    exact g
  constructor
  · apply joined_flux u.reg u.first a
    · intro z
      rw [v.trace₁]
      exact v.tangent₁ z
    · intro z
      rw [v.trace₂]
      exact v.tangent₂ z
    intro z
    rw [total,total,v.trace₁,v.trace₂]
    exact total_at pl (ji z)
  apply joined_flux u.reg u.last b
  · intro z
    rw [v.trace₃]
    exact v.tangent₃ z
  · intro z
    rw [e]
    exact v.tangent₄ z
  intro z
  rw [total,total,v.trace₃,e]
  simpa only [mul_zero] using total_at pl (jo z)

end Rest

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
