/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermImmersion
public import PlasmaLean.Design.CircularIrrationalTorus
public import PlasmaLean.Design.CircularTracePotential

/-! # The analytic circular torus as an immersed seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open Fields Forms Contract
open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

theorem analytic_value (p : Poly) : AnalyticOnNhd ℝ (value p) univ := by
  have add (a b : Poly) (ha : AnalyticOnNhd ℝ (value a) univ)
      (hb : AnalyticOnNhd ℝ (value b) univ) : AnalyticOnNhd ℝ (value (a+b)) univ := by
    have eq : value (a+b) = value a + value b := by
      funext x; simp [value, Polynomial.eval₂_add]
    rw [eq]
    exact ha.add hb
  have mul (a b : Poly) (i : Fin 3) (ha : AnalyticOnNhd ℝ (value a) univ)
      (eq : ∀ x, value b x = value a x * x i) : AnalyticOnNhd ℝ (value b) univ := by
    rw [funext eq]
    intro x hx
    exact (ha x hx).mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).analyticAt x)
  induction p using Polynomial.induction_on with
  | C a =>
    induction a using MvPolynomial.induction_on with
    | C r =>
      rw [show value (Polynomial.C (MvPolynomial.C r)) = fun _ => r by
        funext x; simp [value]]
      exact fun _ _ => analyticAt_const
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | mul_X p j hp => exact mul _ _ j.castSucc hp (fun x => by simp [value])
  | add p q hp hq => exact add _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul _ _ (Fin.last 2) ih (fun x => by simp [value, Polynomial.eval₂_mul])

theorem IrrationalTorus.immersed {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) (ak : AnalyticOnNhd ℝ (torusMap R z) univ) :
    Nonempty (ImmersedSeed (torusMap R z) (target p ∘ torusMap R z) ι) := by
  let K := torusMap R z
  have emb := h.2.2.2.2.1
  obtain ⟨_,tor,_,_,_,_,_,ck,_,_,_,_,_,_,_,dk⟩ := h
  have tp := (tor 1 one_pos).periodicTorus
  have kx (x t : ℝ) : K (x+2*π,t) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_θ (x,t)
  have kt (x t : ℝ) : K (x,t+2*π) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_φ (x,t)
  have c : ContDiff ℝ 2 K := ck.of_le (by norm_num)
  refine ⟨⟨ak,emb.immersion,kx,kt,fun q => 2*q.2 + value p (K q),2,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact (analyticAt_const.mul analyticAt_snd).add (((analytic_value p) _ (mem_univ _)).comp (ak x hx))
  · intro x t
    simp only [kx]
  · intro x t
    simp only [kt]
    ring
  · intro x
    obtain ⟨a,pa,e,_⟩ := dk x
    exact ⟨a,pa,e⟩
  intro q v
  have dk := (c.differentiable (by norm_num) q).hasFDerivAt
  have dot : ⟪toroidal (K q), fderiv ℝ K q v⟫ = v.2 := by
    let r : ℝ → ℝ × ℝ := fun t => q + t • v
    have r0 : r 0 = q := by simp [r]
    have dr : HasDerivAt r v 0 := by
      simpa [r] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
    have dk' : HasFDerivAt K (fderiv ℝ K q) (r 0) := r0.symm ▸ dk
    have d := VacuumBoozer.inner_toroidal_of_hasDerivAt
      (ρ := fun t => R (r t).1 (r t).2) (ϕ := fun t => (r t).2)
      (ζ := fun t => z (r t).1 (r t).2)
      (dk'.comp_hasDerivAt 0 dr) dr.snd ((tor 1 one_pos).R_pos _ _)
    rw [r0] at d
    exact d
  have dp : HasFDerivAt (value p) (innerSL ℝ (PolynomialField.field p (K q))) (K q) := by
    simpa using scaled_potential p 1 (K q)
  have d := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 2).add (dp.comp q dk)
  rw [show (fun x : ℝ × ℝ => 2*x.2 + value p (K x)) =
    ((fun x : ℝ × ℝ => 2*x.2) + value p ∘ K) from rfl, d.fderiv]
  change ⟪(2:ℝ) • toroidal (K q) + PolynomialField.field p (K q), _⟫ =
    2 * v.2 + ⟪PolynomialField.field p (K q), fderiv ℝ K q v⟫
  rw [inner_add_left, real_inner_smul_left, dot]

end PlasmaLean.Circular.Construction.Flow
