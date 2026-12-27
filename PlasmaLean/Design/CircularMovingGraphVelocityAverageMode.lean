/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTest

/-! # Fourier splitting for a single mode -/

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

/-- Momentum average of the Fourier density. -/
def mode (P : ℝ) (φ : Space → ℝ) (f : Space → ℂ) :=
  ∫ p in closedBall (0 : Space) P, φ p • f p

/-- A distributional bound through two momentum derivatives on the streaming source.
Only tests supported on the original observable are used. -/
def Source (m P τ : ℝ) (k : Space) (φ : Space → ℝ) (f : Space → ℂ) (A : ℝ) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
    ∀ C : ℝ, 0 ≤ C → (∀ p ∈ closedBall (0 : Space) P, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i ψ p‖ ≤ C) → ‖mode P (ψ * symbol m τ k) f‖ ≤ C * A

variable {m P τ η : ℝ} {k : Space} {f : Space → ℂ} {φ : Space → ℝ}

private theorem cs (c : Continuous φ) (l : MemLp f 2 (volume.restrict (closedBall 0 P))) :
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

private theorem remainder (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (k : Space) (η : ℝ), 0 < |τ| + ‖k‖ → 0 < η → η ≤ 1/2 →
      (∫ p in closedBall (0 : Space) P,
        ‖φ p - probe φ m τ k η p * symbol m τ k p‖^2) ≤ C * η := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
    c.continuous.continuousOn
  refine ⟨16 * (√(m^2+P^2))^3/m^2 * volume.real (closedBall (0 : Space) (P+1)) * B^2,
    by positivity,fun τ k η pa pe le => ?_⟩
  have ms := slab_measurable hm P τ k η
  have cf := c.continuous.sub ((probe_smooth c hm τ k η).continuous.mul
    (symbol_smooth hm τ k).continuous)
  have h : (∫ p in closedBall (0 : Space) P,
      ‖φ p - probe φ m τ k η p * symbol m τ k p‖^2) ≤
      ∫ p in closedBall (0 : Space) P, (slab m P τ k η).indicator (fun _ => B^2) p := by
    refine integral_mono_ae ((cf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (((continuous_const (y := B^2)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Space) P)).indicator ms) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    have a := probe_error (m := m) φ pa pe hp
    simp only [Real.norm_eq_abs] at *
    by_cases j : p ∈ slab m P τ k η
    · rw [indicator_of_mem j] at a ⊢
      exact pow_le_pow_left₀ (abs_nonneg _) (a.trans (b p hp)) _
    · rw [indicator_of_notMem j] at a ⊢
      exact le_of_eq (by rw [le_antisymm a (abs_nonneg _),zero_pow (by norm_num : 2 ≠ 0)])
  rw [setIntegral_indicator ms,inter_eq_self_of_subset_right
    (show slab m P τ k η ⊆ closedBall (0 : Space) P from inter_subset_left),
    setIntegral_const,smul_eq_mul] at h
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) (slab_volume (P := P) hm pa pe.le le)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at u
  exact h.trans ((mul_le_mul_of_nonneg_right u (sq_nonneg B)).trans (by
    unfold Measure.real
    exact le_of_eq (by ring)))

/-- Single Fourier mode velocity averaging with sources of distributional order two. -/
theorem mode_bound (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ} {k : Space} {η A : ℝ} {f : Space → ℂ},
      0 < |τ| + ‖k‖ → 0 < η → η ≤ 1/2 →
      MemLp f 2 (volume.restrict (closedBall 0 P)) → Source m P τ k φ f A →
      ‖mode P φ f‖^2 ≤ C * (η * (∫ p in closedBall (0 : Space) P, ‖f p‖^2) +
        A^2/(η^6*(|τ|+‖k‖)^2)) := by
  obtain ⟨D,pD,b⟩ := probe_bound c hm P
  obtain ⟨B,pB,h⟩ := remainder c hm P
  refine ⟨2*(B+D^2),by positivity,fun {τ k η A f} pa pe le l s => ?_⟩
  let ψ := probe φ m τ k η
  let g := ψ * symbol m τ k
  have sp : tsupport ψ ⊆ tsupport φ :=
    (tsupport_smul_subset_right (fun _ => (η*(|τ|+‖k‖))⁻¹)
      (φ * filterSymbol m τ k η)).trans tsupport_mul_subset_left
  have u : ‖mode P g f‖ ≤ D/(η^3*(|τ|+‖k‖))*A := s ψ (probe_smooth c hm τ k η)
    sp _ (by positivity) (b τ k η pa pe (by linarith))
  have cg : Continuous g :=
    (probe_smooth c hm τ k η).continuous.mul (symbol_smooth hm τ k).continuous
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Space) P)) :=
    ⟨by simpa using (measure_closedBall_lt_top (μ := volume) (r := P) (x := (0 : Space)))⟩
  have i : IntegrableOn f (closedBall 0 P) := l.integrable (by norm_num)
  have eq : mode P (φ - g) f = mode P φ f - mode P g f := by
    unfold mode
    simp only [Pi.sub_apply,sub_smul]
    exact integral_sub (i.continuousOn_smul c.continuous.continuousOn (isCompact_closedBall _ _))
      (i.continuousOn_smul cg.continuousOn (isCompact_closedBall _ _))
  let J := ∫ p in closedBall (0 : Space) P, ‖f p‖^2
  have pj : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have a : ‖mode P (φ-g) f‖^2 ≤ B*η*J :=
    (cs (c.continuous.sub cg) l).trans (mul_le_mul_of_nonneg_right (h τ k η pa pe le) pj)
  have a' : ‖mode P g f‖^2 ≤ D^2*(A^2/(η^6*(|τ|+‖k‖)^2)) :=
    (pow_le_pow_left₀ (norm_nonneg _) u 2).trans (le_of_eq (by field_simp))
  have y : ‖mode P φ f‖ ≤ ‖mode P (φ-g) f‖ + ‖mode P g f‖ := by
    rw [eq]; exact norm_le_norm_sub_add _ _
  have q := pow_le_pow_left₀ (norm_nonneg _) y 2
  change _ ≤ 2*(B+D^2) * (η*J + _)
  linarith only [q,a,a',sq_nonneg (‖mode P (φ-g) f‖ - ‖mode P g f‖),
    show 0 ≤ D^2*η*J by positivity,
    show 0 ≤ B*(A^2/(η^6*(|τ|+‖k‖)^2)) by positivity]
