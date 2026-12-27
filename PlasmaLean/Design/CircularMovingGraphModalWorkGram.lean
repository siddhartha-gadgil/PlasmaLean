/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphModalWorkBootstrap

/-! # Modal charge and response estimates on a physical pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Q denotes the modal charge after multiplication by the vessel scale.
The tested continuity equation gives its derivative as minus the projected
current J. The electric field is reconstructed with the inverse Gram map. -/
theorem gram_law {Q J : ℝ → V} (G : V ≃L[ℝ] V) {t : ℝ}
    (ac : AbsolutelyContinuousOnInterval Q 0 t)
    (law : ∀ᵐ r ∂volume.restrict (Ioc 0 t), HasDerivAt Q (-J r) r) :
    AbsolutelyContinuousOnInterval (G.symm ∘ Q) 0 t ∧
      ∀ᵐ r ∂volume.restrict (Ioc 0 t),
        HasDerivAt (G.symm ∘ Q) (-G.symm (J r)) r := by
  refine ⟨ac.comp_of_contDiffAt (fun _ _ => G.symm.contDiff.contDiffAt),?_⟩
  filter_upwards [law] with r hr
  rw [← map_neg]
  exact G.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hr

/-- Coercivity survives an operator-norm perturbation below half the
launch lower bound. -/
theorem response_lower {R R₀ : V →L[ℝ] V} {a : ℝ}
    (base : ∀ x, 2*a*‖x‖^2 ≤ ⟪x,R₀ x⟫) (small : ‖R-R₀‖ ≤ a) (x : V) :
    a*‖x‖^2 ≤ ⟪x,R x⟫ := by
  have h := (abs_real_inner_le_norm x ((R-R₀) x)).trans
    (mul_le_mul_of_nonneg_left (((R-R₀).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right small (norm_nonneg _))) (norm_nonneg _))
  change |⟪x,R x - R₀ x⟫| ≤ ‖x‖ * (a*‖x‖) at h
  rw [inner_sub_right] at h
  linarith only [(abs_le.mp h).1,base x]

variable {e P de b w : ℝ → V} {R : ℝ → V →L[ℝ] V}
  {A Λ t L m k a : ℝ} {D : ℝ → ℝ}

/-- The W8 current control, streaming bound and exit moment estimate imply
the normalized W10 and W12 bounds used in the continuation argument.
D is a common time envelope for the squared projected currents. -/
theorem ModalWork.bounds (h : ModalWork e P de b w R a t) (pt : 0 ≤ t)
    (pa : 1 ≤ A) (pl : 0 ≤ Λ)
    (field : ∀ r ∈ Icc 0 t, ‖e r‖ ≤ A * Real.sqrt Λ)
    (terminal : ‖P t‖ ≤ A * Real.sqrt Λ)
    (idiss : IntegrableOn D (Ioc 0 t)) (diss : (∫ r in Ioc 0 t, D r) ≤ Λ)
    (dfield : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖de r‖^2 ≤ A^2 * D r)
    (current : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖P r‖^2 ≤ A^2 * D r)
    (bulk : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖b r‖^2 ≤ A^2 * (D r + (L^2)⁻¹))
    (wall : (∫ r in Ioc 0 t, ‖w r‖) ≤ A * Real.sqrt (m*k))
    (scale : t/L^2 ≤ Λ) (heat : m*k ≤ Λ) :
    WorkBounds e P de b w (2*A^2) Λ t := by
  have ap : 0 ≤ A := zero_le_one.trans pa
  have fac : A * Real.sqrt Λ ≤ 2*A^2 * Real.sqrt Λ :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
  have hi : IntegrableOn (fun r => ‖P r‖^2) (Ioc 0 t) := by
    have c := h.current.continuousOn
    rw [uIcc_of_le pt] at c
    exact ((c.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have d := integral_mono_ae h.ide.integrable (idiss.integrable.const_mul (A^2)) dfield
  have p := integral_mono_ae hi.integrable (idiss.integrable.const_mul (A^2)) current
  rw [integral_const_mul] at d p
  have hd := mul_le_mul_of_nonneg_left diss (sq_nonneg A)
  have z : 0 ≤ A^2*Λ := by positivity
  refine ⟨fun r hr => (field r hr).trans fac,terminal.trans fac,?_,?_,?_,
    (wall.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt heat) ap)).trans fac⟩
  · unfold modalEnergy; linarith only [hd,d,z]
  · unfold modalEnergy; linarith only [hd,p,z]
  have ic : IntegrableOn (fun _ => (L^2)⁻¹) (Ioc 0 t) :=
    integrableOn_const (by simp)
  have j := integral_mono_ae h.ib.integrable
    ((idiss.integrable.add ic.integrable).const_mul (A^2)) bulk
  rw [integral_const_mul] at j
  simp only [Pi.add_apply] at j
  rw [integral_add idiss.integrable ic.integrable,setIntegral_const,Real.volume_real_Ioc_of_le pt,
    sub_zero,smul_eq_mul,← div_eq_mul_inv] at j
  unfold modalEnergy
  linarith only [j,hd,mul_le_mul_of_nonneg_left scale (sq_nonneg A)]

/-- Squared derivative envelope from the inverse Gram bound and the
squared current estimate. -/
theorem gram_current (G : V ≃L[ℝ] V) (bound : ‖G.symm.toContinuousLinearMap‖ ≤ A)
    (J : ℝ → V) (j : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖J r‖^2 ≤ D r) :
    ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖-G.symm (J r)‖^2 ≤ A^2 * D r := by
  filter_upwards [j] with r hr
  have h : ‖G.symm (J r)‖ ≤ A * ‖J r‖ :=
    (G.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [norm_neg]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hr (sq_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
