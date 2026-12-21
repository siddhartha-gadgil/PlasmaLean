/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIrrationalTorus
public import PlasmaLean.Design.CircularGradientPeriods

/-! # Uniform first-order pressure matching on both magnetic interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly}


open Fields Forms Contract
open scoped RealInnerProductSpace

theorem pressure_error {B X : Space} (h : ⟪X,B⟫ = 1) {L : ℝ} (hl : 0 < L) (δ : ℝ) :
    ‖L • B + (δ/L) • X‖^2 - ‖L • B‖^2 - 2*δ = (δ/L)^2 * ‖X‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,h,
    norm_smul (δ/L),mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  ring

/-- The correction is a periodic tangent vector field with a closed dual form.
Its potential has zero poloidal increment. The estimate is for the trace alone. -/
theorem IrrationalTorus.pressure_trace {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : IrrationalTorus p R z ι) :
    let K := torusMap R z
    ∃ (F : ℝ × ℝ → ℝ) (X : ℝ × ℝ → Space) (m M : ℝ),
      ContDiff ℝ 11 F ∧ ContDiff ℝ 1 X ∧ 0 < m ∧ 0 < M ∧
      (∀ x t, F (x+2*π,t) = F (x,t)) ∧ (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      (∀ x t, X (x+2*π,t) = X (x,t)) ∧ (∀ x t, X (x,t+2*π) = X (x,t)) ∧
      ∀ q, X q ∈ range (fderiv ℝ K q) ∧ (∀ v, ⟪X q,fderiv ℝ K q v⟫ = fderiv ℝ F q v) ∧
        ⟪X q,target p (K q)⟫ = 1 ∧ ∀ L δ : ℝ, 0 < L →
          let B := L • target p (K q)
          ‖B + (δ/L) • X q‖^2 - ‖B‖^2 - 2*δ ∈ Icc 0 ((δ/L)^2*M) := by
  intro K
  obtain ⟨_,tor,_,_,emb,_,_,ck,_,m,F,pm,cf,fx,ft,d⟩ := h
  have tp := (tor 1 one_pos).periodicTorus
  have kx (x t : ℝ) : K (x+2*π,t) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_θ (x,t)
  have kt (x t : ℝ) : K (x,t+2*π) = K (x,t) := by
    simpa [K,Prod.mk_add_mk] using tp.torusMap_add_φ (x,t)
  let X := surfaceGrad K F
  obtain ⟨px,pt⟩ := surfaceGrad_periodic kx kt fx ft
  have cx : ContDiff ℝ 1 X :=
    surfaceGrad_smooth (ck.of_le (by norm_num)) (cf.of_le (by norm_num)) emb.immersion
  obtain ⟨M,pm',b⟩ := periodic_bound cx.continuous px pt
  refine ⟨F,X,m,M,cf,cx,pm,pm',fx,ft,px,pt,?_⟩
  intro q
  obtain ⟨mem,eq⟩ := surfaceGrad_spec (F := F) (emb.immersion q)
  obtain ⟨a,pa,dk,df⟩ := d q
  have dot : ⟪X q,target p (K q)⟫ = 1 := by
    have e := eq (ι,1)
    rw [dk,df,real_inner_smul_right] at e
    exact mul_left_cancel₀ pa.ne' (e.trans (mul_one a).symm)
  refine ⟨mem,eq,dot,?_⟩
  intro L δ hl B
  unfold B
  rw [pressure_error dot hl]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (b q) (sq_nonneg _)⟩

end PlasmaLean.Circular.Construction.Flow
