/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCurrentScale
public import PlasmaLean.Design.CircularStressRealized

/-! # Pressure and circulation jumps at coincident interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Stress
open Fields Vacuum

open PolynomialField Design.RationalStellarator Forms Contract Rotation Harmonic Axis Control
open scoped InnerProductSpace

open PlasmaLean.Circular.CoilControl.Newton Real

def meridional (K : Map3) (B : Space → Space) (v : ℝ) :=
  ∫ a in (0:ℝ)..2*π, ⟪B (K (a,v)),fderiv ℝ K (a,v) (1,0)⟫_ℝ

/-- Three traces on one torus. The intermediate field need only exist in a collar
of that torus. This does not assert the existence of a shell of positive width. -/
def Coincident (P : Poly) (R z : ℝ → ℝ → ℝ) (L μ p q s t u x y r d β : ℝ) :=
  let K := torusMap R z
  let B := L • target P
  ∃ (a : WindingTrace K (target P ∘ K) t x r β) (b : AnalyticTrace K (target P ∘ K) u y d)
    (δ ε : ℝ) (V W : Space → Space), 0 < δ ∧ 0 < ε ∧
    (∀ m, V (K m) = a.X m) ∧ (∀ m, W (K m) = b.X m) ∧
    Sheet P R z V δ L μ p q ∧ Sheet P R z W ε L μ p s ∧
    (∀ m, ‖(L • V) (K m)‖^2 = ‖B (K m)‖^2 + 2*μ*(p-q) ∧
      ‖(L • W) (K m)‖^2 = ‖(L • V) (K m)‖^2 + 2*μ*(q-s)) ∧
    ZeroPeriod K B ∧ ZeroPeriod K (L • W) ∧
    ∀ v, meridional K (L • V) v - meridional K B v = L*(2*π*β) ∧
      meridional K (L • W) v - meridional K (L • V) v = -(L*(2*π*β)) ∧
      meridional K (L • V) v - meridional K B v ≠ 0 ∧
      meridional K (L • W) v - meridional K (L • V) v ≠ 0

theorem coincident {P : Poly} {R z : ℝ → ℝ → ℝ} {L μ p q s t u x y r d β : ℝ}
    (a : CurrentSheet P R z L μ p q t x r β) (b : Realized P R z L μ p s u y d)
    (e : L^2*t = μ*(p-q)) (f : L^2*u = μ*(p-s)) (nz : L*(2*π*β) ≠ 0) :
    Coincident P R z L μ p q s t u x y r d β := by
  obtain ⟨A,δ,V,pδ,va,sa,zero,mid⟩ := a
  obtain ⟨D,ε,W,pε,wb,sb,_,last⟩ := b
  refine ⟨A,D,δ,ε,V,W,pδ,pε,va,wb,sa,sb,?_,zero,last,?_⟩
  · intro m
    simp only [Pi.smul_apply,va,wb,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      A.jump,D.jump,Function.comp_apply]
    constructor
    · linear_combination 2*e
    · linear_combination 2*f - 2*e
  · intro v
    unfold meridional
    rw [mid v,zero v,last v]
    simp [nz]

end PlasmaLean.Circular.Construction.Flow.Stress
