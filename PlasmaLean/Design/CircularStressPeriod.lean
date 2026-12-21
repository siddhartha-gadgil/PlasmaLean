/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressBalance


/-! # Vanishing poloidal circulation for both interface traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress

open Real Set Fields Forms PolynomialField Harmonic Axis Control
open PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace

private theorem period {K X : Map3} {F : Label} (cf : ContDiff ℝ 1 F)
    (per : ∀ a u, F (a+2*π,u) = F (a,u))
    (dual : ∀ z v, ⟪X z, fderiv ℝ K z v⟫ = fderiv ℝ F z v) (L u : ℝ) :
    (∫ s in (0:ℝ)..2*π, ⟪L • X (s,u), fderiv ℝ K (s,u) (1,0)⟫) = 0 := by
  let g := fun s => L * F (s,u)
  have c : ContDiff ℝ 1 g := contDiff_const.mul (cf.comp (contDiff_id.prodMk contDiff_const))
  have eq : (fun s => ⟪L • X (s,u), fderiv ℝ K (s,u) (1,0)⟫) = deriv g := by
    funext s
    rw [real_inner_smul_left,dual]
    have d : HasDerivAt (fun t => (t,u)) (1,0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s u)
    exact (((cf.differentiable one_ne_zero (s,u)).hasFDerivAt.comp_hasDerivAt s d).const_mul L).deriv.symm
  have same : g (2*π) = g 0 := by simpa [g] using congrArg (L * ·) (per 0 u)
  rw [eq,intervalIntegral.integral_deriv_eq_sub (fun x _ => c.differentiable one_ne_zero x)
    ((c.continuous_deriv le_rfl).intervalIntegrable _ _),same,sub_self]

theorem trace_period {K B : Map3} {t x r : ℝ} (a : AnalyticTrace K B t x r)
    (_ak : AnalyticOnNhd ℝ K univ) (L u : ℝ) :
    (∫ s in (0:ℝ)..2*π, ⟪L • a.X (s,u),fderiv ℝ K (s,u) (1,0)⟫) = 0 :=
  period a.af.contDiff a.fx a.dual L u

theorem seed_period {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) (_hh : IsHarmonic p) (L u : ℝ) :
    (∫ s in (0:ℝ)..2*π, ⟪L • target p (torusMap R z (s,u)),
      fderiv ℝ (torusMap R z) (s,u) (1,0)⟫) = 0 := by
  obtain ⟨G,cg,pg,_,dual⟩ := h.trace_potential
  exact period (X := target p ∘ torusMap R z) (cg.of_le (by norm_num)) pg dual L u

end PlasmaLean.Circular.Construction.Flow.Stress
