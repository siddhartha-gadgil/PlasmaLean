/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Continuous velocity and tangential gradient identities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace

theorem marked_speed {K B : Map3} {ω b : ℝ} (h : MarkedSeed K B ω b) :
    ∃ a : Plane → ℝ, Continuous a ∧ ∀ z, fderiv ℝ K z (ω,1) = a z • B z := by
  have cb : Continuous B := by
    rw [← h.gradient]
    exact (gradient_analytic h.ak h.af h.imm).continuous
  have cp : Continuous (fun z => fderiv ℝ K z (ω,1)) := continuous_iff_continuousAt.mpr fun z =>
    (h.ak z (mem_univ _)).fderiv.continuousAt.clm_apply continuousAt_const
  have nz (z) : ‖B z‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    obtain ⟨a,_,e⟩ := h.vel z
    have eq : (ω,1) = (0 : Plane) := h.imm z (by simpa [hz] using e)
    simpa using congrArg Prod.snd eq
  refine ⟨fun z => ‖fderiv ℝ K z (ω,1)‖ / ‖B z‖,cp.norm.div cb.norm nz,?_⟩
  intro z
  obtain ⟨a,pa,e⟩ := h.vel z
  dsimp only
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos pa,mul_div_cancel_right₀ _ (nz z)]

theorem trace_gradient {K B : Map3} {ω b x r β : ℝ}
    (h : MarkedSeed K B ω b) (tr : WindingTrace K B 0 x r β) :
    surfaceGrad K tr.F = tr.X := by
  funext z
  obtain ⟨⟨v,hv⟩,dual⟩ := surfaceGrad_spec (F := tr.F) (h.imm z)
  obtain ⟨s,t,_,e,_⟩ := tr.flow z
  have orth : ⟪surfaceGrad K tr.F z - tr.X z,fderiv ℝ K z (v-(s,t))⟫ = 0 := by
    rw [inner_sub_left,dual,tr.dual,sub_self]
  rw [map_sub,hv,e] at orth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp orth)

end PlasmaLean.Circular.Construction.Flow.Persist
