/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMomentFloors

/-! # Velocity moments and mean-subtracted thermal energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {β : ℝ} {f : Space → ℝ}

def number (β : ℝ) (f : Space → ℝ) := ∫ v, f v ∂velocityLaw β false
def momentum (β : ℝ) (f : Space → ℝ) := ∫ v, f v • v ∂velocityLaw β false
def rawEnergy (β : ℝ) (f : Space → ℝ) := ∫ v, f v ∂velocityLaw β true

/-- Kinetic energy relative to the specified frame, in squared speed units. -/
def relativeEnergy (β : ℝ) (f : Space → ℝ) (u : Space) :=
  ∫ v, f v * ‖v-u‖^2 ∂velocityLaw β false

private theorem energy_density (β : ℝ) :
    velocityLaw β true = (velocityLaw β false).withDensity
      (fun v => ENNReal.ofReal (‖v‖^2)) := by
  rw [velocityLaw,velocityLaw,← withDensity_mul _
    (show Measurable (fun v : Space => Liouville.weight β false (‖v‖^2)) from
    (Liouville.measurable_weight β false).comp (by fun_prop)) (by fun_prop)]
  congr 1
  funext v
  simp [Liouville.weight,ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

theorem rawEnergy_eq (β : ℝ) (f : Space → ℝ) :
    rawEnergy β f = ∫ v, f v * ‖v‖^2 ∂velocityLaw β false := by
  rw [rawEnergy,energy_density,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem maxwellian_mean (β : ℝ) : (∫ v, v ∂velocityLaw β false) = 0 := by
  let g := fun v : Space => Liouville.weight β false (‖v‖^2)
  have mg : Measurable g := (Liouville.measurable_weight β false).comp (by fun_prop)
  have fin : ∀ᵐ v ∂(volume : Measure Space), g v < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul mg fin]
  have e := integral_neg_eq_self (fun v : Space => (g v).toReal • v) volume
  have inv (v : Space) : g (-v) = g v := by simp [g]
  simp only [inv,smul_neg,integral_neg] at e
  ext i
  have a := congrArg (fun v : Space => v i) e
  simp only [PiLp.neg_apply] at a
  rw [PiLp.zero_apply]
  linarith

structure FiniteMoments (β : ℝ) (f : Space → ℝ) : Prop where
  mass : Integrable f (velocityLaw β false)
  first : Integrable (fun v => f v • v) (velocityLaw β false)
  second : Integrable (fun v => f v * ‖v‖^2) (velocityLaw β false)

theorem finite_moments (fin : ∀ en, velocityLaw β en univ ≠ ∞) (mf : Measurable f)
    (bd : ∀ v, f v ∈ Icc (0:ℝ) 1) : FiniteMoments β f := by
  have inst (en) : IsFiniteMeasure (velocityLaw β en) := ⟨lt_top_iff_ne_top.mpr (fin en)⟩
  have i (en) : Integrable f (velocityLaw β en) :=
    (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bd v).1]; exact (bd v).2)
  have q : Integrable (fun v => f v * ‖v‖^2) (velocityLaw β false) := by
    have m := i true
    rw [energy_density,integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at m
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm] using m
  refine ⟨i false,?_,q⟩
  apply ((i false).add q).mono' (mf.smul measurable_id).aestronglyMeasurable
  apply ae_of_all
  intro v
  change ‖f v • v‖ ≤ f v + f v * ‖v‖ ^ 2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bd v).1,← mul_one (f v)]
  nlinarith [mul_nonneg (bd v).1 (sq_nonneg (‖v‖-1)),
    mul_nonneg (bd v).1 (norm_nonneg v)]

theorem FiniteMoments.expand (h : FiniteMoments β f) (u : Space) :
    relativeEnergy β f u = rawEnergy β f - 2 * ⟪u,momentum β f⟫ + number β f * ‖u‖^2 := by
  have e (v : Space) : f v * ‖v-u‖^2 =
      f v * ‖v‖^2 - 2 * ⟪u,f v • v⟫ + f v * ‖u‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm,real_inner_smul_right]
    ring
  have i := (h.first.const_inner (𝕜 := ℝ) u).const_mul 2
  simp_rw [relativeEnergy,e]
  have j : Integrable (fun v => f v * ‖v‖^2 - 2 * ⟪u,f v • v⟫) (velocityLaw β false) := h.second.sub i
  rw [integral_add j (h.mass.mul_const _),integral_sub h.second i,
    integral_const_mul,integral_mul_const,integral_inner h.first,rawEnergy_eq]
  rfl


/-- The unnormalized Cauchy–Schwarz bound for momentum follows by testing
the nonnegative relative energy in a frame moving at momentum divided by N. -/
theorem FiniteMoments.momentum_bound (h : FiniteMoments β f) (pos : ∀ v, 0 ≤ f v)
    {N : ℝ} (pn : 0 < N) (cap : number β f ≤ N) :
    ‖momentum β f‖^2 ≤ N * rawEnergy β f := by
  let u := N⁻¹ • momentum β f
  have e : 0 ≤ relativeEnergy β f u :=
    integral_nonneg fun v => mul_nonneg (pos v) (sq_nonneg _)
  rw [h.expand] at e
  have g := e.trans (add_le_add_right (mul_le_mul_of_nonneg_right cap (sq_nonneg ‖u‖)) _)
  unfold u at g
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr pn)] at g
  field_simp at g
  linarith

def drift (β : ℝ) (f : Space → ℝ) := (number β f)⁻¹ • momentum β f

theorem FiniteMoments.centered (h : FiniteMoments β f) (pn : 0 < number β f) :
    relativeEnergy β f (drift β f) =
      rawEnergy β f - ‖momentum β f‖^2 / number β f := by
  rw [h.expand,drift,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pn)]
  field_simp
  ring

theorem survivor_momentum (fin : ∀ en, velocityLaw β en univ ≠ ∞)
    (h : FiniteMoments β f) :
    momentum β (fun v => 1 - f v) = -momentum β f := by
  have j := finite_moments fin (measurable_const (a := (1:ℝ))) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have i : Integrable (fun v : Space => v) (velocityLaw β false) := by
    simpa only [one_smul] using j.first
  simp only [momentum,sub_smul,one_smul]
  rw [integral_sub i h.first,maxwellian_mean,zero_sub]

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
