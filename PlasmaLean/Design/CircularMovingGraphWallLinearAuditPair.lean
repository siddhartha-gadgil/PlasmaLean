/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditIdentify

/-! # Polarization of the completed energy against a smooth test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

theorem face_add {J : Label} (c : Continuous J) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (h : ∀ a, Continuous (L a)) (a d : Motion i o Ψ) :
    faceForm c L h (a+d) = faceForm c L h a +
      2 * ⟪surface (h a),surface (c.mul (h d))⟫ + faceForm c L h d := by
  have it (w : Motion i o Ψ) : Integrable (fun z => J z * L w z ^ 2) cellMeasure :=
    cell_integrable (c.mul ((h w).pow 2))
  have m : Integrable (fun z => L a z * (J z * L d z)) cellMeasure :=
    cell_integrable ((h a).mul (c.mul (h d)))
  simp only [faceForm_apply, Load.potential, surface_pair, map_add, Pi.add_apply,Pi.mul_apply]
  rw [← integral_const_mul, ← integral_add (it a) (m.const_mul _)]
  erw [← integral_add ((it a).add (m.const_mul 2)) (it d)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.add_apply]
  ring

theorem polar (a d : Motion i o Ψ) :
    2 * form s.j (s.i a) (s.i d) = action u γ (a+d) - action u γ a - action u γ d := by
  have e := s.norm_sq (a+d)
  simp only [map_add,norm_add_sq_real,s.norm_sq] at e
  rw [form,s.lift,s.lift]
  linarith

variable (e : Strain u s) (k : Labels u s)

set_option maxHeartbeats 800000 in
theorem paired (x : s.V) (d : Motion i o Ψ) :
    form s.j x (s.i d) =
      μ⁻¹ * (⟪e.B₁ x,Q₁ i o Ψ v d⟫ + ⟪e.B₂ x,Q₂ i o Ψ v d⟫ +
          ⟪e.B₃ x,responseMap u d⟫ +
          ⟪k.f x,surface ((jump_reg u).1.mul (labels d u.reg u.ref.oo).1.continuous)⟫ +
          ⟪k.g x,surface ((jump_reg u).2.mul (labels d u.reg u.ref.oo).2.2.1.continuous)⟫) +
      (γ*p*⟪e.d₁ x,div₁ i o Ψ v d⟫ + γ*q*⟪e.d₂ x,div₂ i o Ψ v d⟫) := by
  induction x using s.dense.induction_on with
  | hp => exact isClosed_eq (by unfold form; fun_prop) (by fun_prop)
  | ih a =>
    rw [e.eq₁,e.eq₂,e.eq₃,e.eq₄,e.eq₅,k.inner,k.outer]
    have h := polar u s a d
    simp only [action,add_apply,smul_apply,smul_eq_mul,
      normForm_apply,map_add,norm_add_sq_real] at h
    erw [face_add (jump_reg u).1 height₁ (fun y => (labels y u.reg u.ref.oo).1.continuous),
      face_add (jump_reg u).2 height₂ (fun y => (labels y u.reg u.ref.oo).2.2.1.continuous)] at h
    linear_combination (norm := ring!) h / 2

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
