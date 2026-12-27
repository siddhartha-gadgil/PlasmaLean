/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAveragePhysical
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Phase-space formulation of averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped FourierTransform

variable {P : ℝ} {φ : Space → ℝ} {f : E × Space → ℂ}

/-- Restricted momentum measure. -/
abbrev ν (P : ℝ) := volume.restrict (closedBall (0 : Space) P)

/-- The space-time spectrum, retaining momentum as a parameter. -/
def spectrum (f : E × Space → ℂ) (x : E) (p : Space) := 𝓕 (fun y => f (y,p)) x

/-- Physical space-time observable. -/
def observe (P : ℝ) (φ : Space → ℝ) (f : E × Space → ℂ) (x : E) :=
  mode P φ (fun p => f (x,p))

theorem spectrum_measurable (h : Measurable f) :
    Measurable (Function.uncurry (spectrum f)) := by
  have b : Measurable (fun w : (E × Space) × E =>
      𝐞 (-⟪w.2,w.1.1⟫) • f (w.2,w.1.2)) := by
    simp_rw [Circle.smul_def]
    have d : Continuous (fun w : (E × Space) × E => 𝐞 (-⟪w.2,w.1.1⟫)) := continuous_fourierChar.comp (by fun_prop)
    exact (continuous_subtypeVal.comp d).measurable.smul (h.comp (by fun_prop))
  change Measurable (fun w : E × Space => 𝓕 (fun y => f (y,w.2)) w.1)
  simp_rw [Real.fourier_eq]
  exact b.stronglyMeasurable.integral_prod_right.measurable

theorem commute (c : Continuous φ)
    (i : Integrable f (volume.prod (ν P))) (x : E) :
    𝓕 (observe P φ f) x = mode P φ (spectrum f x) := by
  have b : Integrable (fun w : E × Space => 𝐞 (-⟪w.1,x⟫) • φ w.2 • f w)
      (volume.prod (ν P)) := by
    have h : Continuous (fun w : E × Space => 𝐞 (-⟪w.1,x⟫)) :=
      continuous_fourierChar.comp (by fun_prop)
    obtain ⟨C,k⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn c.continuousOn
    refine (i.norm.const_mul C).mono'
      (h.aestronglyMeasurable.smul ((c.comp continuous_snd).aestronglyMeasurable.smul
        i.aestronglyMeasurable)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
      (μ := volume) (s := closedBall (0 : Space) P) measurableSet_closedBall)] with w hw
    simp only [Circle.smul_def,norm_smul,Circle.norm_coe,one_mul]
    exact mul_le_mul_of_nonneg_right (k _ hw) (norm_nonneg _)
  rw [Real.fourier_eq]
  simp only [observe,mode,spectrum,Real.fourier_eq,Circle.smul_def]
  have j := integral_integral_swap (f := fun y p => 𝐞 (-⟪y,x⟫) • φ p • f (y,p)) b
  simp only [Circle.smul_def] at j
  simp_rw [← integral_smul]
  convert j using 1
  simp_rw [smul_comm (_ : ℂ) (_ : ℝ)]

/-- Partial Plancherel on space-time × momentum with precisely the original energy. -/
theorem spectrum_energy (h : Measurable f)
    (i : Integrable f (volume.prod (ν P))) (l : MemLp f 2 (volume.prod (ν P))) :
    (∀ᵐ x ∂volume, MemLp (spectrum f x) 2 (ν P)) ∧
    Integrable (fun x => ∫ p, ‖spectrum f x p‖^2 ∂ν P) ∧
    (∫ x, ∫ p, ‖spectrum f x p‖^2 ∂ν P) = ∫ w, ‖f w‖^2 ∂volume.prod (ν P) := by
  let g := Function.uncurry (spectrum f)
  have s := (memLp_two_iff_integrable_sq_norm l.aestronglyMeasurable).mp l
  have a : ∀ᵐ p ∂ν P, Integrable (fun x => ‖g (x,p)‖^2) ∧
      (∫ x, ‖f (x,p)‖^2) = ∫ x, ‖g (x,p)‖^2 := by
    filter_upwards [i.prod_left_ae,s.prod_left_ae] with p ip sp
    have u : MemLp (fun x => f (x,p)) 2 :=
      (memLp_two_iff_integrable_sq_norm (h.comp (by fun_prop)).aestronglyMeasurable).mpr sp
    have d := (Lp.memLp _).ae_eq (fourier_ae ip u)
    exact ⟨(memLp_two_iff_integrable_sq_norm d.aestronglyMeasurable).mp d,parseval ip u⟩
  have b : Integrable (fun w => ‖g w‖^2) (volume.prod (ν P)) := by
    refine (integrable_prod_iff'
      (show Measurable (fun w => ‖g w‖^2) from ((spectrum_measurable h).norm.pow_const
        2)).aestronglyMeasurable).mpr ⟨a.mono (fun _ hp => hp.1),?_⟩
    refine s.integral_prod_right.congr (a.mono fun p hp => ?_)
    simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using hp.2
  refine ⟨b.prod_right_ae.mono (fun x hx => (memLp_two_iff_integrable_sq_norm
    (spectrum_measurable h).of_uncurry_left.aestronglyMeasurable).mpr hx),b.integral_prod_left,?_⟩
  rw [integral_prod_symm _ s]
  exact (integral_integral_swap (f := fun x p => ‖spectrum f x p‖^2) b).trans
    (integral_congr_ae (a.mono fun _ hp => hp.2.symm))
theorem observable_cs {f : Space → ℂ} (c : Continuous φ) (l : MemLp f 2 (volume.restrict (closedBall 0 P))) :
    ‖mode P φ f‖^2 ≤ (∫ p in closedBall (0 : Space) P, ‖φ p‖^2) *
      (∫ p in closedBall (0 : Space) P, ‖f p‖^2) := by
  let μ := volume.restrict (closedBall (0 : Space) P)
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using
    (measure_closedBall_lt_top (μ := volume) (r := P) (x := (0 : Space)))⟩
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn c.continuousOn
  have a : MemLp φ 2 μ := MemLp.of_bound c.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_closedBall).mono h)
  have b := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun p => ‖φ p‖)
    (g := fun p => ‖f p‖) HolderConjugate.two_two
    (Filter.Eventually.of_forall fun p => norm_nonneg _) (Filter.Eventually.of_forall fun p => norm_nonneg _)
    (by simpa using a.norm) (by simpa [μ] using l.norm)
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two] at b
  have u := norm_integral_le_integral_norm (μ := μ) (fun p => φ p • f p)
  simp only [norm_smul] at u
  refine (pow_le_pow_left₀ (norm_nonneg _) (u.trans b) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]


theorem observe_bound (h : Measurable f) (c : Continuous φ) {C : ℝ}
    (b : ∀ p ∈ closedBall (0 : Space) P, ‖φ p‖ ≤ C)
    (i : Integrable f (volume.prod (ν P))) (l : MemLp f 2 (volume.prod (ν P))) :
    Integrable (observe P φ f) ∧ MemLp (observe P φ f) 2 ∧
      (∫ x, ‖observe P φ f x‖) ≤ C * ∫ w, ‖f w‖ ∂volume.prod (ν P) := by
  have d : Integrable (fun w : E × Space => φ w.2 • f w) (volume.prod (ν P)) :=
    i.bdd_smul C (c.comp continuous_snd).aestronglyMeasurable
      ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
        measurableSet_closedBall)).mono fun w hw => b _ hw)
  have u : Integrable (observe P φ f) := d.integral_prod_left
  refine ⟨u,(memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mpr ?_,?_⟩
  · have s := (memLp_two_iff_integrable_sq_norm l.aestronglyMeasurable).mp l
    refine (s.integral_prod_left.const_mul (∫ p, ‖φ p‖^2 ∂ν P)).mono'
      (u.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [s.prod_right_ae] with x hx
    rw [Real.norm_eq_abs,abs_pow,abs_norm]
    exact observable_cs c ((memLp_two_iff_integrable_sq_norm
      (h.comp (by fun_prop)).aestronglyMeasurable).mpr hx)
  · have v : (∫ x, ‖observe P φ f x‖) ≤ ∫ w, ‖φ w.2 • f w‖ ∂volume.prod (ν P) := by
      rw [integral_prod _ d.norm]
      exact integral_mono u.norm d.norm.integral_prod_left (fun _ => norm_integral_le_integral_norm _)
    rw [← integral_const_mul]
    refine v.trans (integral_mono_ae d.norm (i.norm.const_mul _) ?_)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
      (μ := volume) (s := closedBall (0 : Space) P) measurableSet_closedBall)] with w hw
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (b _ hw) (norm_nonneg _)

/-- Momentum averaging lemma for differences of localized phase densities. Only the
physical L¹ and L² budgets, weak testing of phase densities, and the weak streaming
equation with an L² Fourier source bound are needed. -/
theorem averaging {m : ℝ} {τ : E → ℝ} {k : E → Space}
    (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {u : ℕ → E × Space → ℂ} {A : ℕ → E → ℝ}
    (meas : ∀ n, Measurable (u n))
    (i : ∀ n, Integrable (u n) (volume.prod (ν P)))
    (l : ∀ n, MemLp (u n) 2 (volume.prod (ν P)))
    (a : ∀ n, MemLp (A n) 2)
    (src : ∀ n, ∀ᵐ x ∂volume, Source m P (τ x) (k x) φ (spectrum (u n) x) (A n x))
    {M B : ℝ} (bd : ∀ n, (∫ w, ‖u n w‖^2 ∂volume.prod (ν P)) + (∫ x, (A n x)^2) ≤ M)
    (dom : ∀ n, (∫ w, ‖u n w‖ ∂volume.prod (ν P)) ≤ B)
    (wk : ∀ h : E × Space → ℂ, Continuous h →
      (∃ C, ∀ x, ∀ p ∈ closedBall (0 : Space) P, ‖h (x,p)‖ ≤ C) →
      Tendsto (fun n => ∫ w, h w * u n w ∂volume.prod (ν P)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖observe P φ (u n) x‖^2) atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
    c.continuous.continuousOn
  have e := fun n => spectrum_energy (meas n) (i n) (l n)
  have d := fun n => observe_bound (meas n) c.continuous b (i n) (l n)
  have j : ∀ n, Integrable (fun x => A n x ^2) := by
    intro n
    simpa [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm (a n).aestronglyMeasurable).mp (a n)
  refine physical c hm freq (f := fun n => spectrum (u n)) (A := A) (M := M)
    (B := |C| * B) ?_ (fun n => (e n).2.1.add (j n)) ?_ (fun n => (d n).2.1)
    (fun n => (d n).1) ?_ ?_
  · intro n
    filter_upwards [(e n).1,src n] with x hx hy
    exact ⟨commute c.continuous (i n) x,hx,hy⟩
  · intro n
    unfold cost
    rw [integral_add (e n).2.1 (j n), (e n).2.2]
    exact bd n
  · intro n
    exact (d n).2.2.trans (mul_le_mul (le_abs_self _) (dom n)
      (integral_nonneg fun _ => norm_nonneg _) (abs_nonneg _))
  · intro x
    let h := fun w : E × Space => (𝐞 (-⟪w.1,x⟫) : ℂ) * (φ w.2 : ℂ)
    have cv : Continuous (fun w : E × Space => 𝐞 (-⟪w.1,x⟫)) :=
      continuous_fourierChar.comp (by fun_prop)
    refine (wk h ((continuous_subtypeVal.comp cv).mul
      (Complex.continuous_ofReal.comp (c.continuous.comp continuous_snd)))
        ⟨C,fun y p hp => by simpa [h] using b p hp⟩).congr ?_
    intro n
    have z : Integrable (fun w => h w * u n w) (volume.prod (ν P)) := by
      refine ((i n).norm.const_mul C).mono' ?_ ?_
      · exact (((continuous_subtypeVal.comp cv).mul
          (Complex.continuous_ofReal.comp (c.continuous.comp continuous_snd))).aestronglyMeasurable.mul
          (i n).aestronglyMeasurable)
      · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_closedBall)] with w hw
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [h] using b w.2 hw) (norm_nonneg _)
    rw [integral_prod _ z, Real.fourier_eq]
    simp only [observe,mode,Circle.smul_def,Complex.real_smul,smul_eq_mul,h,mul_assoc,
      integral_const_mul]
