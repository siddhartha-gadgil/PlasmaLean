/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.IrrationalSection
public import PlasmaLean.Theory.Contract.SectionFlow

/-! # Irrational field tori with injective parametrization -/

public section
namespace PlasmaLean.Contract
open Real Set Function Forms Fields Vacuum

/-- With injectivity supplied directly, no choice of a winding angle is needed
for immersion. A stationary tangent would force an entire section to collapse. -/
theorem FieldTorus.embedded_of_injective_irrational
    {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (hT : FieldTorus B R z ι) (inj : InjectiveModPeriods R z) (hι : Irrational ι)
    (hR : ContDiff ℝ 2 (fun p : ℝ × ℝ => R p.1 p.2))
    (hz : ContDiff ℝ 2 (fun p : ℝ × ℝ => z p.1 p.2))
    (hB : ∀ θ φ, ContDiffAt ℝ 1 B (cylPoint (R θ φ) φ (z θ φ))) :
    EmbeddedTorus R z := by
  have points (θ θ' φ : ℝ) (a : R θ φ = R θ' φ) (b : z θ φ = z θ' φ) :
      ∃ m : ℤ, θ' = θ + 2 * π * m := by
    have eq : torusMap R z (θ,φ) = torusMap R z (θ',φ) := by
      change cylPoint (R θ φ) φ (z θ φ) = cylPoint (R θ' φ) φ (z θ' φ)
      rw [a,b]
    obtain ⟨m,_,e⟩ := inj _ _ eq
    exact ⟨m,congrArg Prod.fst e⟩
  apply hT.embeddedTorus hR hz points
  intro θ φ h0
  have step := (hT.section_return hR hz hB).2
  have rreg : ContDiff ℝ 2 (fun x => R x φ) := hR.comp (contDiff_id.prodMk contDiff_const)
  have zreg : ContDiff ℝ 2 (fun x => z x φ) := hz.comp (contDiff_id.prodMk contDiff_const)
  let f := fun x => (deriv (fun u => R u φ) x, deriv (fun u => z u φ) x)
  have hc : Continuous f := (rreg.continuous_deriv (by norm_num)).prodMk
    (zreg.continuous_deriv (by norm_num))
  have dper {g : ℝ → ℝ} (hp : Periodic g (2 * π)) : Periodic (deriv g) (2 * π) := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun F : ℝ → ℝ => deriv F x) (funext hp)
  have hp : Periodic f (2 * π) := fun x =>
    Prod.ext (dper (fun u => hT.per_θ_R u φ) x) (dper (fun u => hT.per_θ_z u φ) x)
  have hs (x : ℝ) (hx : f x ∈ ({0} : Set (ℝ × ℝ))) : f (x + 2 * π * ι) ∈ ({0} : Set _) := by
    obtain ⟨a,b⟩ := step x φ ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    exact Prod.ext a b
  have he (x : ℝ) : f x = 0 := periodic_mem_closed_of_irrational_return
    hc hp isClosed_singleton hι (Prod.ext h0.1 h0.2 : f θ = 0) hs x
  obtain ⟨m,hm⟩ := points 0 π φ
    (is_const_of_deriv_eq_zero (rreg.differentiable (by norm_num))
      (fun u => congrArg Prod.fst (he u)) 0 π)
    (is_const_of_deriv_eq_zero (zreg.differentiable (by norm_num))
      (fun u => congrArg Prod.snd (he u)) 0 π)
  have h : (1:ℝ) = 2*m := mul_left_cancel₀ pi_pos.ne' (by linarith)
  have h' : (1:ℤ) = 2*m := by exact_mod_cast h
  omega

end PlasmaLean.Contract
