/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Winding rigidity along one shared lifted trajectory -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem coincide {K B : Map3} {ω b x r β : ℝ}
    (h : MarkedSeed K B ω b) (tr : WindingTrace K B 0 x r β)
    (eq : ∃ z : Plane, ∀ t : ℝ, tr.X (z + t • (ω,1)) = B (z + t • (ω,1))) : x = ω := by
  obtain ⟨z,eq⟩ := eq
  let p : ℝ → Plane := fun t => z + t • (ω,1)
  have slope (t : ℝ) : fderiv ℝ tr.A (p t) (ω,1) = x := by
    obtain ⟨a,_,vel⟩ := h.vel (p t)
    obtain ⟨v,w,_,flow,d⟩ := tr.flow (p t)
    have e : ((ω,1) : Plane) = a • (v,w) := by
      apply h.imm (p t)
      rw [map_smul,flow,vel]
      exact congrArg (fun y => a • y) (eq t).symm
    have ew : 1 = a*w := congrArg Prod.snd e
    rw [e,map_smul,d,smul_eq_mul,mul_left_comm,← ew,mul_one]
  have da : Differentiable ℝ tr.A := fun z => (tr.aa z (mem_univ _)).differentiableAt
  have d (s : ℝ) : HasDerivAt (fun t => tr.A (p t)-t*x) 0 s := by
    have dp : HasDerivAt p (ω,1) s := by
      simpa [p] using ((hasDerivAt_id' s).smul_const ((ω,1):Plane)).const_add z
    have D : HasDerivAt (tr.A ∘ p) x s := by
      simpa only [slope] using (da (p s)).hasFDerivAt.comp_hasDerivAt s dp
    simpa [Function.comp_def] using D.fun_sub ((hasDerivAt_id' s).mul_const x)
  obtain ⟨M,_,bd⟩ := periodic_scalar_bound
    (f := fun q => tr.A q - q.1) (da.continuous.sub continuous_fst)
    (by intro a t; simp [tr.px]) (by intro a t; simp [tr.pu])
  by_contra ne
  let t := (2*M+1)/(x-ω)
  have ht : t*(x-ω) = 2*M+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have same := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  have lo := (abs_le.mp (bd z)).1
  have hi := (abs_le.mp (bd (p t))).2
  change tr.A (p t) - (z.1 + t*ω) ≤ M at hi
  simp only [show p 0 = z by simp [p],zero_mul,sub_zero] at same
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist
