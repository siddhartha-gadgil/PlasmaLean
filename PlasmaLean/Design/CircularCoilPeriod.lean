/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.IrrationalSection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The remaining period in the coil-control argument -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Real MeasureTheory

/-- In straight angles, invariance along one irrational winding kills all
nonconstant modes of the weighted obstruction. -/
theorem irrational_constant {ω : ℝ} {w : ℝ × ℝ → ℝ} (irr : Irrational ω)
    (dw : Differentiable ℝ w) (pa : ∀ x y, w (x+2*π,y) = w (x,y))
    (pu : ∀ x y, w (x,y+2*π) = w (x,y))
    (inv : ∀ z, fderiv ℝ w z (ω,1) = 0) : ∀ z, w z = w 0 := by
  have line (x t : ℝ) : w (x+t*ω,t) = w (x,0) := by
    let p := fun s : ℝ => (x+s*ω,s)
    have h (s : ℝ) : HasDerivAt (w ∘ p) 0 s := by
      have d : HasDerivAt p (ω,1) s := by
        simpa [p] using (((hasDerivAt_id' s).mul_const ω).const_add x).prodMk (hasDerivAt_id' s)
      rw [← inv (p s)]
      exact (dw (p s)).hasFDerivAt.comp_hasDerivAt s d
    simpa [p] using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0
  have base (x : ℝ) : w (x,0) = w 0 := by
    apply Contract.periodic_mem_closed_of_irrational_return
      (f := fun a => w (a,0)) (U := {w 0}) (x₀ := 0)
      (dw.continuous.comp (continuous_id.prodMk continuous_const)) (fun a => pa a 0)
      isClosed_singleton irr (by rfl) _ x
    intro a ha
    have hz := pu (a+2*π*ω) 0
    rw [zero_add,line] at hz
    exact hz.symm.trans ha
  rintro ⟨x,y⟩
  simpa using (line (x-y*ω) y).trans (base _)

private theorem swap {f : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f x y) =
      ∫ y in (0:ℝ)..2*π, ∫ x in (0:ℝ)..2*π, f x y := by
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    c.continuousOn).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- The exact part of a meridian response does not affect its period pairing. -/
theorem meridian_mean (ω : ℝ) {v : ℝ × ℝ → ℝ} (cv : ContDiff ℝ 1 v)
    (pa : ∀ x y, v (x+2*π,y) = v (x,y)) (pu : ∀ x y, v (x,y+2*π) = v (x,y)) :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, 1 + fderiv ℝ v (x,y) (ω,1)) =
      (2*π)^2 := by
  let A := fun x y => 1 + ω * fderiv ℝ v (x,y) (1,0)
  let B := fun x y => fderiv ℝ v (x,y) (0,1)
  have c (z : ℝ × ℝ) : Continuous (fun p => fderiv ℝ v p z) :=
    (cv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ca : Continuous (Function.uncurry A) := continuous_const.add
    (continuous_const.mul (c (1,0)))
  have dv := cv.differentiable one_ne_zero
  have inner (x : ℝ) : (∫ y in (0:ℝ)..2*π, 1 + fderiv ℝ v (x,y) (ω,1)) =
      ∫ y in (0:ℝ)..2*π, A x y := by
    have db (y : ℝ) : HasDerivAt (fun t => v (x,t)) (B x y) y :=
      (dv (x,y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    have ib : IntervalIntegrable (B x) volume 0 (2*π) :=
      ((c (0,1)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have ia : IntervalIntegrable (A x) volume 0 (2*π) :=
      (ca.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have e (y : ℝ) : 1 + fderiv ℝ v (x,y) (ω,1) = A x y + B x y := by
      unfold A B
      rw [show (ω,(1:ℝ)) = ω • ((1,0) : ℝ × ℝ) + (0,1) by simp,
        map_add,map_smul,smul_eq_mul,add_assoc]
    simp_rw [e]
    rw [intervalIntegral.integral_add ia ib,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => db y) ib]
    simp [show v (x,2*π) = v (x,0) by simpa using pu x 0]
  have outer (y : ℝ) : (∫ x in (0:ℝ)..2*π, A x y) = 2*π := by
    let D := fun x => fderiv ℝ v (x,y) (1,0)
    have dd (x : ℝ) : HasDerivAt (fun t => v (t,y)) (D x) x :=
      (dv (x,y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    have id' : IntervalIntegrable D volume 0 (2*π) :=
      ((c (1,0)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    change (∫ x in (0:ℝ)..2*π, 1 + ω * D x) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const (id'.const_mul ω),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dd x) id']
    simp [show v (2*π,y) = v (0,y) by simpa using pa 0 y]
  simp_rw [inner]
  rw [swap ca]
  simp_rw [outer]
  simp [pow_two]
  ring

/-- Once the exact controls yield invariance of the weighted obstruction,
one meridian with response du + dv eliminates the constant mode. -/
theorem meridian_kills {ω : ℝ} {w ρ g v : ℝ × ℝ → ℝ}
    (irr : Irrational ω) (dw : Differentiable ℝ w)
    (pa : ∀ x y, w (x+2*π,y) = w (x,y)) (pu : ∀ x y, w (x,y+2*π) = w (x,y))
    (inv : ∀ z, fderiv ℝ w z (ω,1) = 0)
    (weight : ∀ z, w z = ρ z * g z) (pos : ∀ z, 0 < ρ z)
    (cv : ContDiff ℝ 1 v)
    (va : ∀ x y, v (x+2*π,y) = v (x,y)) (vu : ∀ x y, v (x,y+2*π) = v (x,y))
    (pair : (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
      w (x,y) * (1 + fderiv ℝ v (x,y) (ω,1))) = 0) :
    g = 0 := by
  have eq := irrational_constant irr dw pa pu inv
  have ec (x y : ℝ) : w (x,y) = w 0 := eq _
  simp_rw [ec,intervalIntegral.integral_const_mul] at pair
  rw [meridian_mean ω cv va vu] at pair
  have z0 := (mul_eq_zero.mp pair).resolve_right (by positivity)
  funext z
  exact (mul_eq_zero.mp ((weight z).symm.trans ((eq z).trans z0))).resolve_left (pos z).ne'

end PlasmaLean.Circular.CoilControl
