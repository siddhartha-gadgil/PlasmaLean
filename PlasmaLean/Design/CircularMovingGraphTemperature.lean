/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTemperatureMoments

/-! # Local thermal temperature bounds for a killed Maxwellian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory
open scoped ENNReal

/-- Scalar temperature in squared speed units, with the local drift removed.
Multiply by particle mass over the Boltzmann constant for kelvin. -/
def thermalTemp (β : ℝ) (p : Space → ℝ) : ℝ :=
  let f := fun v => 1 - p v
  relativeEnergy β f (drift β f) / (3 * number β f)

/-- Initial Maxwellian temperature in the same units. -/
def referenceTemp (β : ℝ) : ℝ :=
  (velocityLaw β true).real univ / (3 * (velocityLaw β false).real univ)

variable {β δ : ℝ} {S : Set Space} {p : Space → Space → ℝ} {x : Space}

private theorem moment_upper (h : MomentFloors β δ S p) (en : Bool)
    (mf : Measurable (p x)) (bd : ∀ v, p x v ∈ Icc (0:ℝ) 1) :
    (∫ v, (1 - p x v) ∂velocityLaw β en) ≤ (velocityLaw β en).real univ := by
  have inst : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr (h.total en).1⟩
  have i : Integrable (p x) (velocityLaw β en) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bd v).1]; exact (bd v).2)
  rw [integral_sub (integrable_const _) i,integral_const,smul_eq_mul,mul_one]
  exact sub_le_self _ (integral_nonneg fun v => (bd v).1)

/-- Momentum loss is second order after squaring. The smallness uses both the
missing energy and missing mass bounds, and needs no directional symmetry of p. -/
theorem MomentFloors.squared_momentum (h : MomentFloors β δ S p)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (pd : 0 < δ) (hx : x ∈ S) :
    ‖momentum β (fun v => 1-p x v)‖^2 ≤
      δ * (velocityLaw β false).real univ * (δ * (velocityLaw β true).real univ) := by
  have fin := fun en => (h.total en).1
  have mf : Measurable (p x) := mp.comp (measurable_const.prodMk measurable_id)
  have fm := finite_moments fin mf (bd x)
  have pos := mul_pos pd (h.total false).2
  rw [survivor_momentum fin fm,norm_neg]
  exact (fm.momentum_bound (fun v => (bd x v).1) pos (h.pointwise false x hx).1.le).trans
    (mul_le_mul_of_nonneg_left (h.pointwise true x hx).1.le pos.le)

private theorem thermal_bounds {N E n e m : ℝ}
    (pd : 0 < δ) (hd : δ < 1/2) (pN : 0 < N) (pE : 0 < E)
    (nl : (1-δ)*N < n) (nu : n ≤ N) (el : (1-δ)*E < e) (eu : e ≤ E)
    (pm : 0 ≤ m) (bd : m ≤ δ*N*(δ*E)) :
    (1-2*δ)*(E/(3*N)) ≤ (e - m/n)/(3*n) ∧
    (e - m/n)/(3*n) ≤ (E/(3*N))/(1-δ) := by
  have d : 0 < 1-δ := by linarith
  have d2 : 0 < 1-2*δ := by linarith
  have pn := (mul_pos d pN).trans nl
  have msmall : m/n ≤ δ*E := by
    rw [div_le_iff₀ pn]
    apply bd.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1-δ) pN.le).trans nl.le)
      (mul_pos pd pE).le
  constructor
  · rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left nu (by norm_num : (0:ℝ) ≤ 3))).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have num := (sub_le_self e (div_nonneg pm pn.le)).trans eu
    calc
      _ ≤ E / (3*n) := div_le_div_of_nonneg_right num (by positivity)
      _ ≤ E / (3*((1-δ)*N)) :=
        div_le_div_of_nonneg_left pE.le (by positivity) (by linarith)
      _ = _ := by field_simp

theorem MomentFloors.temperature (h : MomentFloors β δ S p)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (pd : 0 < δ) (hd : δ < 1/2) (hx : x ∈ S) :
    (1-2*δ)*referenceTemp β ≤ thermalTemp β (p x) ∧
    thermalTemp β (p x) ≤ referenceTemp β/(1-δ) := by
  have mf : Measurable (p x) := mp.comp (measurable_const.prodMk measurable_id)
  have fm := finite_moments (β := β) (fun en => (h.total en).1)
    (show Measurable (fun v => 1-p x v) from measurable_const.sub mf)
    (fun v => ⟨sub_nonneg.mpr (bd x v).2,sub_le_self _ (bd x v).1⟩)
  have pn := (mul_pos (by linarith : 0 < 1-δ) (h.total false).2).trans
    (h.pointwise false x hx).2
  simp only [thermalTemp,referenceTemp,fm.centered pn]
  exact thermal_bounds pd hd (h.total false).2 (h.total true).2
    (h.pointwise false x hx).2 (moment_upper h false mf (bd x))
    (h.pointwise true x hx).2 (moment_upper h true mf (bd x))
    (sq_nonneg _) (h.squared_momentum mp bd pd hx)


/-- The surviving mean velocity contributes only a quadratic relative error
to the measured squared speed. -/
theorem MomentFloors.drift_sq (h : MomentFloors β δ S p)
    (mp : Measurable (Function.uncurry p)) (bd : ∀ x v, p x v ∈ Icc (0:ℝ) 1)
    (pd : 0 < δ) (hd : δ < 1) (hx : x ∈ S) :
    ‖drift β (fun v => 1-p x v)‖^2 ≤ (δ/(1-δ))^2 * (3 * referenceTemp β) := by
  let f := fun v => 1-p x v
  let N := (velocityLaw β false).real univ
  let E := (velocityLaw β true).real univ
  have pn : 0 < N := (h.total false).2
  have pe : 0 < E := (h.total true).2
  have d : 0 < 1-δ := sub_pos.mpr hd
  have lo : (1-δ)*N < number β f := (h.pointwise false x hx).2
  have nn := (mul_pos d pn).trans lo
  change ‖(number β f)⁻¹ • momentum β f‖^2 ≤ _ * (3 * (E / (3*N)))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nn),mul_pow,inv_pow,
    inv_mul_eq_div]
  calc
    _ ≤ (δ*N*(δ*E))/(number β f)^2 := div_le_div_of_nonneg_right
      (h.squared_momentum mp bd pd hx) (sq_nonneg _)
    _ ≤ (δ*N*(δ*E))/((1-δ)*N)^2 := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by gcongr)
    _ = _ := by field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
