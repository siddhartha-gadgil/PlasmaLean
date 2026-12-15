/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.AxisymmetricCurrent
public import PlasmaLean.Theory.Fields.ShellTheorem

/-!
# A circular coil of prescribed thickness (paper, Example [loop], explicit profile)

Source: the paper's Example [loop], "An explicit potential": with `γ(t) = (a cos t, a sin t, 0)`
and a radial profile `η` of integral one supported in `|y| < h < a`, the current
`J(y) = I ∫₀^{2π} η(y - γ(t)) γ'(t) dt` has, outside the coil, the vector potential of the thin
loop, `A(x) = I ∫ G(x - γ(t)) γ'(t) dt`, hence `B(0) = (I / 2a) e_z` and the exterior flux is the
elliptic integral of the loop.

* `meridDist_le`: the distance to the circle is at least the meridional distance
  `√((R - a)² + z²)`, so the exterior of the coil contains `{meridDist > h}`;
* `thick_potential`: the Newton potential of `J` equals `loopPotential` there (Newton's shell
  theorem, `Shell.integral_shell`, plus Fubini, in place of the paper's mean value property).

Consequently `B = curl A` agrees with `loopField` on the open exterior, so the thin-loop results
(`loopField_center`, `loopFlux_cyl`, `weakQS_loop`) apply there. The paper session withdrew the
thick-coil example (2026-12-15); the field-level corollaries were not pursued.

The profile is only assumed continuous and nonnegative (the paper takes it smooth).
-/

open scoped RealInnerProductSpace Gradient Topology
open Set MeasureTheory Filter Real Metric

public section
noncomputable section

namespace PlasmaLean.Fields.ThickCoil

open PlasmaLean.Geometry PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Fields.Loop
  PlasmaLean.Fields.Axisym WithLp

/-! ## Geometry of the coil -/

/-- The meridional distance `√((R - a)² + z²)` from `x` to the circle of radius `a`. -/
def meridDist (a : ℝ) (x : Space) : ℝ := √((√(x 0 ^ 2 + x 1 ^ 2) - a) ^ 2 + x 2 ^ 2)

theorem continuous_meridDist (a : ℝ) : Continuous (meridDist a) := by
  unfold meridDist; fun_prop

theorem norm_circularTangent (a t : ℝ) : ‖circularTangent a t‖ = |a| := by
  rw [Shell.norm_eq_split]
  simp only [circularTangent, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show (-a * sin t) ^ 2 + (a * cos t) ^ 2 + (0 : ℝ) ^ 2 = a ^ 2 by
    linear_combination a ^ 2 * sin_sq_add_cos_sq t, Real.sqrt_sq_eq_abs]

theorem norm_circularCoil (a t : ℝ) : ‖circularCoil a 0 t‖ = |a| := by
  rw [Shell.norm_eq_split]
  simp only [circularCoil, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show (a * cos t) ^ 2 + (a * sin t) ^ 2 + (0 : ℝ) ^ 2 = a ^ 2 by
    linear_combination a ^ 2 * cos_sq_add_sin_sq t, Real.sqrt_sq_eq_abs]

/-- **The meridional distance bounds the distance to every point of the circle** (paper,
Example [loop]: "a nearest point of the coil can be taken at the same azimuth"). -/
theorem meridDist_le {a : ℝ} (ha : 0 ≤ a) (x : Space) (t : ℝ) :
    meridDist a x ≤ ‖x - circularCoil a 0 t‖ := by
  rw [meridDist, Shell.norm_eq_split]
  apply Real.sqrt_le_sqrt
  simp only [circularCoil, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  set ρ := √(x 0 ^ 2 + x 1 ^ 2)
  have hρ : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hcs : x 0 * cos t + x 1 * sin t ≤ ρ := by
    have h1 : (x 0 * cos t + x 1 * sin t) ^ 2 ≤ ρ ^ 2 := by
      rw [hρ]
      nlinarith [sq_nonneg (x 0 * sin t - x 1 * cos t), sin_sq_add_cos_sq t]
    exact abs_le_of_sq_le_sq' h1 hρ0 |>.2
  have key : (x 0 - a * cos t) ^ 2 + (x 1 - a * sin t) ^ 2 + (x 2 - 0) ^ 2 -
      ((ρ - a) ^ 2 + x 2 ^ 2) = 2 * a * (ρ - (x 0 * cos t + x 1 * sin t)) := by
    linear_combination (-1 : ℝ) * hρ + a ^ 2 * sin_sq_add_cos_sq t
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hcs)]

/-- The exterior of the coil of tube radius `h`: meridional distance greater than `h`. -/
def Exterior (a h : ℝ) : Set Space := {x | h < meridDist a x}

theorem isOpen_exterior (a h : ℝ) : IsOpen (Exterior a h) :=
  isOpen_lt continuous_const (continuous_meridDist a)

theorem offWire_of_exterior {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) {x : Space}
    (hx : x ∈ Exterior a h) : OffWire a 0 x := fun t e => by
  have := (hh.trans_lt hx).trans_le (meridDist_le ha x t)
  rw [e, norm_zero] at this
  exact lt_irrefl 0 this

/-! ## The current and its potential -/

/-- **The thick-coil current** `J(y) = I ∫₀^{2π} η(|y - γ(t)|) γ'(t) dt`. -/
def thickCurrent (I a : ℝ) (η : ℝ → ℝ) (y : Space) : Space :=
  I • ∫ t in (0 : ℝ)..2 * π, η ‖y - circularCoil a 0 t‖ • circularTangent a t

/-- The standing hypotheses on the profile: continuous, nonnegative, vanishing from `h` on, and
of integral one. -/
structure Profile (η : ℝ → ℝ) (h : ℝ) : Prop where
  cont : Continuous η
  nonneg : ∀ r, 0 ≤ η r
  supp : ∀ r, h ≤ r → η r = 0
  integral_one : ∫ z : Space, η ‖z‖ = 1

/-- **Outside the coil the thick coil has the potential of the thin loop** (paper,
Example [loop]: `A(x) = I ∫ G(x - γ(t)) γ'(t) dt`). -/
theorem thick_potential {η : ℝ → ℝ} {h a : ℝ} (hη : Profile η h) (hh : 0 < h) (ha : 0 < a)
    (μ₀ I : ℝ)
    {x : Space} (hx : x ∈ Exterior a h) :
    newtonPotential μ₀ (thickCurrent I a η) x = loopPotential μ₀ I a 0 x := by
  set γ := circularCoil a 0
  set γ' := circularTangent a
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  set md := meridDist a x
  have hx' : h < md := hx
  have hmd : ∀ t, md ≤ ‖x - γ t‖ := meridDist_le ha.le x
  -- the bound for the profile
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 h)
    hη.cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hh.le⟩)
  have hM' : ∀ r, 0 ≤ r → |η r| ≤ M := fun r hr => by
    by_cases hrh : r ≤ h
    · exact hM r ⟨hr, hrh⟩
    · rw [hη.supp r (lt_of_not_ge hrh).le, abs_zero]
      exact hM0
  set F : Space → ℝ → Space := fun y t => (‖x - y‖⁻¹ * η ‖y - γ t‖) • γ' t with hF
  set C := (md - h)⁻¹ * M * |a|
  have hC : 0 ≤ C := by
    have : 0 < md - h := by linarith
    positivity
  -- integrability on the product
  have hint : Integrable (Function.uncurry F) ((volume : Measure Space).prod ν) := by
    have hγc : Continuous γ := continuous_circularCoil a 0
    have hm : Measurable (Function.uncurry F) := by
      have h1 : Measurable fun p : Space × ℝ => ‖x - p.1‖⁻¹ := by fun_prop
      have h2 : Continuous fun p : Space × ℝ => η ‖p.1 - γ p.2‖ :=
        hη.cont.comp (by fun_prop)
      exact (h1.mul h2.measurable).smul
        ((continuous_circularTangent a).measurable.comp measurable_snd)
    set S : Set (Space × ℝ) := closedBall (0 : Space) (a + h) ×ˢ univ
    have hS : MeasurableSet S := measurableSet_closedBall.prod MeasurableSet.univ
    have hg : Integrable (S.indicator fun _ => C) ((volume : Measure Space).prod ν) := by
      refine (integrable_indicator_iff hS).mpr (integrableOn_const ?_)
      rw [Measure.prod_prod]
      refine ENNReal.mul_ne_top measure_closedBall_lt_top.ne ?_
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top.ne
    refine hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    obtain ⟨y, t⟩ := p
    change ‖(‖x - y‖⁻¹ * η ‖y - γ t‖) • γ' t‖ ≤ _
    by_cases h0 : η ‖y - γ t‖ = 0
    · rw [h0, mul_zero, zero_smul, norm_zero]
      exact indicator_nonneg (fun _ _ => hC) _
    have hlt : ‖y - γ t‖ < h := lt_of_not_ge fun e => h0 (hη.supp _ e)
    have hyS : (y, t) ∈ S := by
      refine ⟨?_, mem_univ _⟩
      rw [mem_closedBall, dist_zero_right]
      calc ‖y‖ ≤ ‖y - γ t‖ + ‖γ t‖ := norm_le_norm_sub_add y (γ t)
        _ ≤ a + h := by rw [norm_circularCoil, abs_of_pos ha]; linarith
    rw [indicator_of_mem hyS, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs,
      norm_circularTangent]
    have hd : md - h ≤ ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x y (γ t)
      linarith [hmd t]
    have hdpos : 0 < md - h := by linarith
    have h1 : ‖x - y‖⁻¹ ≤ (md - h)⁻¹ := inv_anti₀ hdpos hd
    have h2 : |η ‖y - γ t‖| ≤ M := hM' _ (norm_nonneg _)
    calc ‖x - y‖⁻¹ * |η ‖y - γ t‖| * |a| ≤ (md - h)⁻¹ * M * |a| := by
          gcongr
      _ = C := rfl
  -- the inner integral by the shell theorem
  have hinner : ∀ t, ∫ y, F y t = ‖x - γ t‖⁻¹ • γ' t := fun t => by
    simp only [hF]
    rw [integral_smul_const]
    congr 1
    have e1 : ∫ y : Space, ‖x - y‖⁻¹ * η ‖y - γ t‖ = ∫ y : Space, η ‖y - γ t‖ * ‖x - y‖⁻¹ :=
      integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    rw [e1, Shell.integral_shell η hη.cont.measurable hη.nonneg hη.supp (γ t) x
      (hx'.trans_le (hmd t)), integral_sub_right_eq_self (fun y : Space => η ‖y‖) (γ t),
      hη.integral_one, mul_one]
  have key : ∫ y, ‖x - y‖⁻¹ • thickCurrent I a η y =
      I • ∫ t in (0 : ℝ)..2 * π, ‖x - γ t‖⁻¹ • γ' t := by
    have e : ∀ y, ‖x - y‖⁻¹ • thickCurrent I a η y = I • ∫ t, F y t ∂ν := fun y => by
      rw [thickCurrent, intervalIntegral.integral_of_le (by positivity), smul_comm,
        ← integral_smul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [hF, smul_smul, γ, γ']
    simp only [e]
    rw [integral_smul, integral_integral_swap hint, intervalIntegral.integral_of_le
      (by positivity)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t => hinner t)
  rw [newtonPotential_apply, key, loopPotential, smul_smul]
  congr 1
  ring

end PlasmaLean.Fields.ThickCoil
