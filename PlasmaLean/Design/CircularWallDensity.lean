/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallThinEnergy

/-! # Testing with a continuous density on an angular face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory

theorem faceMean_add {F G : Plane → ℂ} (cf : Continuous F) (cg : Continuous G) :
    faceMean (F+G) = faceMean F + faceMean G := by
  have c {Y : Plane → ℂ} (cy : Continuous Y) :
      Continuous (fun x : ℝ => ∫ y in (0:ℝ)..2*π, Y (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact cy
  have h (x : ℝ) : (∫ y in (0:ℝ)..2*π, (F+G) (x,y)) =
      (∫ y in (0:ℝ)..2*π, F (x,y)) + ∫ y in (0:ℝ)..2*π, G (x,y) :=
    intervalIntegral.integral_add
      ((show Continuous (fun y => F (x,y)) by fun_prop).intervalIntegrable ..)
      ((show Continuous (fun y => G (x,y)) by fun_prop).intervalIntegrable ..)
  unfold faceMean
  simp_rw [h]
  rw [intervalIntegral.integral_add ((c cf).intervalIntegrable ..)
    ((c cg).intervalIntegrable ..),mul_add]

theorem faceMean_conj (F : Plane → ℂ) :
    faceMean (fun z => conj (F z)) = conj (faceMean F) := by
  simp only [faceMean,intervalIntegral.integral_of_le two_pi_pos.le,integral_conj,
    map_mul,map_pow,map_inv₀,map_ofNat,Complex.conj_ofReal]

private theorem faceMean_norm (F : Plane → ℂ) :
    faceMean (fun z => F z * conj (F z)) = (faceCost F : ℂ) := by
  simp only [faceCost_real,faceMean,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem face_cauchy {F G : Plane → ℂ} (cf : Continuous F) (cg : Continuous G) :
    ‖faceMean (F*G)‖^2 ≤ faceCost F * faceCost G := by
  let m := faceMean (F*G)
  have quad (s : ℝ) :
      0 ≤ faceCost F * (s*s) + 2*‖m‖^2*s + ‖m‖^2*faceCost G := by
    let Y := fun z => (s:ℂ)*F z + m*conj (G z)
    have cy : Continuous Y := by unfold Y; fun_prop
    have eq : (fun z => Y z * conj (Y z)) =
        ((fun z => ((s:ℂ)*s)*(F z*conj (F z))) +
        (fun z => ((s:ℂ)*conj m)*((F*G) z))) +
        ((fun z => ((s:ℂ)*m)*conj ((F*G) z)) +
        (fun z => (m*conj m)*(G z*conj (G z)))) := by
      funext z
      simp [Y]
      ring
    have e := faceMean_norm Y
    rw [eq,faceMean_add (by fun_prop) (by fun_prop),
      faceMean_add (by fun_prop) (by fun_prop),faceMean_add (by fun_prop) (by fun_prop)] at e
    simp only [faceMean_mul,faceMean_norm,faceMean_conj] at e
    have em : faceMean (F*G) = m := rfl
    rw [em] at e
    have e' : ((faceCost F * (s*s) + 2*‖m‖^2*s + ‖m‖^2*faceCost G : ℝ) : ℂ) =
        (faceCost Y : ℂ) := by
      rw [← e]
      simp only [← Complex.normSq_eq_norm_sq,Complex.ofReal_add,Complex.ofReal_mul,
        Complex.ofReal_ofNat,← Complex.mul_conj]
      ring
    rw [Complex.ofReal_inj.mp e']
    exact faceCost_nonneg cy
  have h := discrim_le_zero quad
  unfold discrim at h
  change ‖m‖^2 ≤ _
  by_contra! gt
  have p := mul_nonneg (faceCost_nonneg cf) (faceCost_nonneg cg)
  nlinarith [mul_pos (lt_of_le_of_lt p gt) (sub_pos.mpr gt)]

theorem density_test {ρ : Plane → ℂ} (c : Continuous ρ) :
    ∃ T : FaceTest, (∀ φ, Continuous φ → T φ = faceMean (ρ*φ)) ∧
      ∀ φ, Continuous φ → ‖T φ‖^2 ≤ faceCost ρ * faceCost φ := by
  let P : Submodule ℂ (Plane → ℂ) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun h k => Continuous.add h k
      smul_mem' := fun s _ h => Continuous.const_smul h s }
  let L : P →ₗ[ℂ] ℂ :=
    { toFun := fun f => faceMean (ρ * f.val)
      map_add' := by
        intro f g
        change faceMean (ρ * (f.val + g.val)) = _
        rw [mul_add]
        exact faceMean_add (c.mul f.property) (c.mul g.property)
      map_smul' := by
        intro s f
        change faceMean (ρ * (s • f.val)) = s * faceMean (ρ * f.val)
        rw [mul_smul_comm]
        exact faceMean_mul _ _ }
  obtain ⟨T,e⟩ := L.exists_extend
  have act (φ : Plane → ℂ) (h : Continuous φ) : T φ = faceMean (ρ*φ) :=
    DFunLike.congr_fun e (⟨φ,h⟩ : P)
  exact ⟨T,act,fun φ h => by rw [act φ h]; exact face_cauchy c h⟩

end PlasmaLean.Circular.Construction.Flow.Persist
