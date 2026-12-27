/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Time-integrated field work from the modal kinetic equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Integrated squared magnitude of the modal field. -/
def modalEnergy (e : ℝ → V) (t : ℝ) := ∫ s in Ioc 0 t, ‖e s‖^2

private theorem paired {e P de b w : V} {R : V →L[ℝ] V} {a M : ℝ}
    (pa : 0 < a) (co : a*‖e‖^2 ≤ ⟪e,R e⟫) (bd : ‖e‖ ≤ M) :
    a*‖e‖^2 ≤ 2*(⟪e,R e + b + w⟫ + ⟪de,P⟫) +
      ‖de‖^2 + ‖P‖^2 + a⁻¹*‖b‖^2 + (2*M)*‖w‖ := by
  have h : 2*‖e‖*‖b‖ ≤ a*‖e‖^2 + a⁻¹*‖b‖^2 := by
    field_simp
    nlinarith only [sq_nonneg (a*‖e‖-‖b‖)]
  rw [inner_add_right,inner_add_right]
  nlinarith only [h,co,sq_nonneg (‖de‖-‖P‖),
    (abs_le.mp (abs_real_inner_le_norm de P)).1,
    (abs_le.mp (abs_real_inner_le_norm e b)).1,
    (abs_le.mp ((abs_real_inner_le_norm e w).trans
      (mul_le_mul_of_nonneg_right bd (norm_nonneg _)))).1]

/-- Kinetic moment hypotheses on a candidate time interval. The wall term w
only needs an integrable norm, unlike the volume term b. -/
structure ModalWork (e P de b w : ℝ → V) (R : ℝ → V →L[ℝ] V) (a t : ℝ) : Prop where
  field : AbsolutelyContinuousOnInterval e 0 t
  current : AbsolutelyContinuousOnInterval P 0 t
  init : P 0 = 0
  dfield : ∀ᵐ r ∂volume.restrict (Ioc 0 t), HasDerivAt e (de r) r
  response : ∀ᵐ r ∂volume.restrict (Ioc 0 t),
    HasDerivAt P (R r (e r) + b r + w r) r
  coercive : ∀ᵐ r ∂volume.restrict (Ioc 0 t), a*‖e r‖^2 ≤ ⟪e r,R r (e r)⟫
  ide : IntegrableOn (fun r => ‖de r‖^2) (Ioc 0 t)
  ib : IntegrableOn (fun r => ‖b r‖^2) (Ioc 0 t)
  iw : IntegrableOn (fun r => ‖w r‖) (Ioc 0 t)

variable {e P de b w : ℝ → V} {R : ℝ → V →L[ℝ] V} {a t M C Λ : ℝ}

/-- Integration by parts followed by Young's inequality absorbs half the
response. Multiplying by two removes all factors of one half. -/
theorem ModalWork.integrated (h : ModalWork e P de b w R a t) (pt : 0 ≤ t)
    (pa : 0 < a) (bd : ∀ r ∈ Icc 0 t, ‖e r‖ ≤ M) :
    a * modalEnergy e t ≤ 2*⟪e t,P t⟫ + modalEnergy de t + modalEnergy P t +
      a⁻¹ * modalEnergy b t + (2*M)*(∫ r in Ioc 0 t, ‖w r‖) := by
  let f := fun r => ⟪e r,P r⟫
  have hf : AbsolutelyContinuousOnInterval f 0 t :=
    (h.field.prodMk h.current).comp_of_contDiffAt (φ := fun x : V × V => ⟪x.1,x.2⟫)
      (fun _ _ => (contDiff_fst.inner ℝ contDiff_snd).contDiffAt)
  have idf := (intervalIntegrable_iff_integrableOn_Ioc_of_le pt).mp hf.intervalIntegrable_deriv
  have eq : (∫ r in Ioc 0 t, deriv f r) = ⟪e t,P t⟫ := by
    simpa only [intervalIntegral.integral_of_le pt,f,h.init,inner_zero_right,sub_zero]
      using hf.integral_deriv_eq_sub
  have ii {u : ℝ → V} (hu : AbsolutelyContinuousOnInterval u 0 t) :
      IntegrableOn (fun r => ‖u r‖^2) (Ioc 0 t) := by
    have cc := hu.continuousOn
    rw [uIcc_of_le pt] at cc
    exact ((cc.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have a1 := idf.integrable.const_mul (2:ℝ)
  have a2 := a1.add h.ide.integrable
  have a3 := a2.add (ii h.current).integrable
  have a4 := a3.add (h.ib.integrable.const_mul a⁻¹)
  have m := a4.add (h.iw.integrable.const_mul (2*M))
  have ih := integral_mono_ae ((ii h.field).integrable.const_mul a) m
  have z := ih (by
    filter_upwards [h.dfield,h.response,h.coercive,ae_restrict_mem measurableSet_Ioc]
      with r dr pr cr hr
    have d : deriv f r = _ := (dr.inner ℝ pr).deriv
    simpa only [Pi.add_apply,d] using
      (paired (de := de r) (P := P r) (b := b r) (w := w r) pa cr (bd r (Ioc_subset_Icc_self hr))))
  simp only [Pi.add_apply] at z
  rw [integral_add (f := fun r => 2*deriv f r + ‖de r‖^2 + ‖P r‖^2 + a⁻¹*‖b r‖^2)
      a4 (h.iw.integrable.const_mul (2*M)),
    integral_add (f := fun r => 2*deriv f r + ‖de r‖^2 + ‖P r‖^2) a3 (h.ib.integrable.const_mul a⁻¹),
    integral_add (f := fun r => 2*deriv f r + ‖de r‖^2) a2 (ii h.current).integrable,
    integral_add a1 h.ide.integrable] at z
  simp only [integral_const_mul,eq] at z
  exact z

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
