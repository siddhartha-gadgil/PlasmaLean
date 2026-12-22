/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDifferenceDefs

/-! # Quadratic forcing bounds for differences in the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries


variable {P : Angles → Angles} {X Y : ℂ → Angles} {Ω b M ε e J R δ : ℝ}

theorem CanonicalData.jac_real (h : CanonicalData P X Ω b M ε e J R)
    (pb : 0 < b) (t : ℝ) {v : Angles} (rv : RealPair v) : RealPair (jac P X t v) := by
  have ht : |(t:ℂ).im| < b := by simpa using pb
  have d := (h.ret t ht).hasFDerivAt.comp_hasDerivAt _ (h.hol t ht).hasDerivAt
  have r : RealPair (jac P X t (deriv X t)) := by
    have r' := real_tangent (X := P ∘ X) h.real.ret t d.differentiableAt
    rw [d.deriv] at r'
    exact r'
  let a := v.1 / (deriv X t).1
  let c := v.2 - a * (deriv X t).2
  have ra : a.im = 0 := by simp [a,Complex.div_im,rv.1,(h.real.tangent t).1]
  have rc : c.im = 0 := by simp [c,Complex.mul_im,ra,rv.2,(h.real.tangent t).2]
  have eq : v = a • deriv X t + c • ((0,1):Angles) := by
    ext1
    · simp [a,div_mul_cancel₀ _ (h.regular t ht)]
    · simp [c]
  rw [eq,map_add,map_smul,map_smul]
  have s := h.real.vertical t
  simp [RealPair,Complex.mul_im,r.1,r.2,s.1,s.2,ra,rc]

theorem CanonicalData.difference_bands (h : CanonicalData P X Ω b M ε e J R)
    (pb : 0 < b) (hol : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ Y z)
    (per : Periods P Y (fun _ => 1)) (real : Reality P Y (fun _ => 1))
    (close : ∀ z : ℂ, |z.im| < b → ‖Y z-X z‖ ≤ δ) (fits : δ ≤ R) :
    Band b (2*M^4*(J*δ^2)) (fun z => (deltaForce P X Y Ω z).1) ∧
    Band b (2*M^4*(J*δ^2)) (fun z => (deltaForce P X Y Ω z).2) ∧
    RealLine (fun z => (deltaForce P X Y Ω z).1) ∧
    RealLine (fun z => (deltaForce P X Y Ω z).2) := by
  have p (z) : deltaForce P X Y Ω (z+2*π) = deltaForce P X Y Ω z := by
    unfold deltaForce
    rw [add_right_comm z _ (Ω:ℂ),h.periods.tangent_per,h.periods.jac_per,
      per.curve,h.periods.curve,h.periods.ret,h.periods.ret,add_sub_add_right_eq_sub,
      add_right_comm (P (X z)),add_sub_add_right_eq_sub]
  have r (t : ℝ) : RealPair (deltaForce P X Y Ω t) := by
    have v : RealPair (Y t-X t) := by
      simp [RealPair,(real.curve t).1,(real.curve t).2,(h.real.curve t).1,(h.real.curve t).2]
    have j := h.jac_real pb t v
    have u : RealPair (deriv X (t+(Ω:ℂ))) := by simpa using h.real.tangent (t+Ω)
    simp [-map_sub,RealPair,deltaForce,components,Complex.div_im,Complex.mul_im,j.1,j.2,u.1,u.2,
      (real.ret t).1,(real.ret t).2,(h.real.ret t).1,(h.real.ret t).2]
  have d (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ (deltaForce P X Y Ω) z := by
    have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
    have du := (h.deriv_hol hy).comp z (f := fun w : ℂ => w+Ω) (by fun_prop)
    have dm : Y z ∈ Metric.closedBall (X z) R := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (close z hz).trans fits
    have dy := ((h.tube z hz _ dm).1.comp z (hol z hz))
    have dx := (h.ret z hz).comp z (h.hol z hz)
    have dj := (h.tube z hz _ (Metric.mem_closedBall_self h.pr.le)).2.1.comp z (h.hol z hz)
    have dr := dy.sub (dx.add (dj.clm_apply ((hol z hz).sub (h.hol z hz))))
    have a := dr.fst.div du.fst (h.regular _ hy)
    exact a.prodMk (((dr.snd.sub (a.mul du.snd)).mul du.fst).div_const 1)
  have bd (z : ℂ) (hz : |z.im| < b) : ‖deltaForce P X Y Ω z‖ ≤ 2*M^4*(J*δ^2) := by
    have hy : |(z+(Ω:ℂ)).im| < b := by simpa using hz
    refine (components_norm h.one (h.tangent _ hy) (h.angleInv _ hy) (h.densityInv _ hy)
      _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [add_sub_cancel] using h.taylor hz (close z hz) fits
  exact ⟨⟨fun z hz => (d z hz).fst,fun z hz => (norm_fst_le _).trans (bd z hz),
      fun z => congrArg Prod.fst (p z)⟩,
    ⟨fun z hz => (d z hz).snd,fun z hz => (norm_snd_le _).trans (bd z hz),
      fun z => congrArg Prod.snd (p z)⟩,fun t => (r t).1,fun t => (r t).2⟩

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
