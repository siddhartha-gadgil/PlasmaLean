/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAveragePhase
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Streaming equation tested against plane waves -/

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

/-- Fourier testing commutes with integrating a continuous momentum weight. -/
theorem wave (c : Continuous φ) (i : Integrable f (volume.prod (ν P))) (x : E) :
    mode P φ (spectrum f x) =
      ∫ w, 𝐞 (-⟪w.1,x⟫) • φ w.2 • f w ∂volume.prod (ν P) := by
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
  rw [← commute c i, Real.fourier_eq,integral_prod _ b]
  simp only [observe,mode,Circle.smul_def,integral_smul]

variable {ι : Type} [Fintype ι] {m H : ℝ} {τ : E → ℝ} {k : E → Space}

/-- Source channels. An amplitude multiplies each momentum test operator. The
operator can vary with the approximation, including second differences of rotations.
The bound is localized to the support of the chosen momentum test. -/
structure Stream (m P H : ℝ) (τ : E → ℝ) (k : E → Space) (φ : Space → ℝ)
    (f : E × Space → ℂ) (a : ι → E × Space → ℂ) (D : ι → (Space → ℝ) → Space → ℝ) : Prop where
  meas : ∀ j, Measurable (a j)
  finite : ∀ j, Integrable (a j) (volume.prod (ν P))
  square : ∀ j, MemLp (a j) 2 (volume.prod (ν P))
  cont : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ → ∀ j, Continuous (D j ψ)
  bound : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
    ∀ C : ℝ, 0 ≤ C → (∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i ψ p‖ ≤ C) →
    ∀ j, ∀ p ∈ closedBall (0 : Space) P, ‖D j ψ p‖ ≤ H*C
  /-- Plane waves are legitimate after localization; constants such as 1/(2πi)
  are absorbed into the source amplitudes. -/
  balance : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ → ∀ x,
    (∫ w, 𝐞 (-⟪w.1,x⟫) • (ψ w.2 * symbol m (τ x) (k x) w.2) • f w ∂volume.prod (ν P)) =
      ∑ j, ∫ w, 𝐞 (-⟪w.1,x⟫) • D j ψ w.2 • a j w ∂volume.prod (ν P)

variable {a : ι → E × Space → ℂ} {D : ι → (Space → ℝ) → Space → ℝ}

def factor (ι : Type) [Fintype ι] (P H : ℝ) :=
  (Fintype.card ι : ℝ) * volume.real (closedBall (0 : Space) P) * H^2

def sourceSize (P H : ℝ) (a : ι → E × Space → ℂ) (x : E) :=
  √(factor ι P H * ∑ j, ∫ p, ‖spectrum (a j) x p‖^2 ∂ν P)

theorem Stream.size (s : Stream m P H τ k φ f a D) :
    MemLp (sourceSize P H a) 2 ∧
    (∫ x, (sourceSize P H a x)^2) =
      factor ι P H * ∑ j, ∫ w, ‖a j w‖^2 ∂volume.prod (ν P) := by
  have l := fun j => spectrum_energy (s.meas j) (s.finite j) (s.square j)
  have e : ∀ x, sourceSize P H a x ^2 =
      factor ι P H * ∑ j, ∫ p, ‖spectrum (a j) x p‖^2 ∂ν P := fun x =>
    Real.sq_sqrt (mul_nonneg (by unfold factor; positivity)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
  have r := (integrable_finsetSum Finset.univ (fun j _ => (l j).2.1)).const_mul (factor ι P H)
  constructor
  · rw [memLp_two_iff_integrable_sq_norm (by
      exact continuous_sqrt.comp_aestronglyMeasurable r.aestronglyMeasurable)]
    simp only [Real.norm_eq_abs,sq_abs,e]
    exact r
  · simp_rw [e]
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => (l j).2.1)]
    simp_rw [fun j => (l j).2.2]

theorem Stream.source (s : Stream m P H τ k φ f a D)
    (hm : 0 < m) (i : Integrable f (volume.prod (ν P))) :
    ∀ᵐ x ∂volume, Source m P (τ x) (k x) φ (spectrum f x) (sourceSize P H a x) := by
  have l : ∀ᵐ x ∂volume, ∀ j, MemLp (spectrum (a j) x) 2 (ν P) :=
    ae_all_iff.mpr fun j => (spectrum_energy (s.meas j) (s.finite j) (s.square j)).1
  filter_upwards [l] with x hx
  intro ψ c sp C pC b
  have v := wave (c.continuous.mul (symbol_smooth hm (τ x) (k x)).continuous) i x
  simp only [Pi.mul_apply] at v
  rw [v,s.balance ψ c sp x]
  let z := fun j => mode P (D j ψ) (spectrum (a j) x)
  have eq : ∀ j, (∫ w, 𝐞 (-⟪w.1,x⟫) • D j ψ w.2 • a j w ∂volume.prod (ν P)) = z j :=
    fun j => (wave (s.cont ψ c sp j) (s.finite j) x).symm
  simp_rw [eq]
  have bd : ∀ j, ‖z j‖^2 ≤
      (volume.real (closedBall (0 : Space) P) * (H*C)^2) *
        (∫ p, ‖spectrum (a j) x p‖^2 ∂ν P) := by
    intro j
    refine (observable_cs (s.cont ψ c sp j) (hx j)).trans
      (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _))
    have y := (isCompact_closedBall (0 : Space) P)
    have u := integral_mono_ae (μ := ν P)
      (((s.cont ψ c sp j).norm.pow 2).continuousOn.integrableOn_compact y)
      ((continuous_const (y := (H*C)^2)).continuousOn.integrableOn_compact y)
      ((ae_restrict_mem measurableSet_closedBall).mono fun p hp =>
        pow_le_pow_left₀ (norm_nonneg _) (s.bound ψ c sp C pC b j p hp) 2)
    rw [ν,setIntegral_const,smul_eq_mul] at u
    exact u
  have w := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun j => ‖z j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at w
  have q := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ z) 2).trans w
  have r := q.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => bd j))
    (Nat.cast_nonneg _))
  rw [← Finset.mul_sum] at r
  apply le_of_sq_le_sq _ (by unfold sourceSize; positivity)
  rw [mul_pow,sourceSize,Real.sq_sqrt (mul_nonneg (by unfold factor; positivity)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))]
  exact r.trans_eq (by unfold factor; ring)


/-- Strong convergence from weak convergence of localized density differences and
a physical weak balance with order-two momentum sources of uniformly bounded L² cost. -/
theorem streaming_averaging (c : ContDiff ℝ ∞ φ) (hm : 0 < m)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {u : ℕ → E × Space → ℂ} {a : ℕ → ι → E × Space → ℂ}
    {D : ℕ → ι → (Space → ℝ) → Space → ℝ}
    (meas : ∀ n, Measurable (u n))
    (i : ∀ n, Integrable (u n) (volume.prod (ν P)))
    (l : ∀ n, MemLp (u n) 2 (volume.prod (ν P)))
    (str : ∀ n, Stream m P H τ k φ (u n) (a n) (D n))
    {M B : ℝ} (bd : ∀ n, (∫ w, ‖u n w‖^2 ∂volume.prod (ν P)) +
      factor ι P H * (∑ j, ∫ w, ‖a n j w‖^2 ∂volume.prod (ν P)) ≤ M)
    (dom : ∀ n, (∫ w, ‖u n w‖ ∂volume.prod (ν P)) ≤ B)
    (wk : ∀ h : E × Space → ℂ, Continuous h →
      (∃ C, ∀ x, ∀ p ∈ closedBall (0 : Space) P, ‖h (x,p)‖ ≤ C) →
      Tendsto (fun n => ∫ w, h w * u n w ∂volume.prod (ν P)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖observe P φ (u n) x‖^2) atTop (𝓝 0) := by
  apply averaging c hm freq meas i l (fun n => (str n).size.1)
    (fun n => (str n).source hm (i n)) (M := M) _ dom wk
  intro n
  rw [(str n).size.2]
  exact bd n
