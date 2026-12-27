/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageMode

/-! # Strong convergence of frequency averages -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {m P : ℝ} {φ : Space → ℝ} {τ : E → ℝ} {k : E → Space}

/-- Total spectral budget per frequency. -/
def cost (P : ℝ) (f : E → Space → ℂ) (A : E → ℝ) (x : E) :=
  (∫ p in closedBall (0 : Space) P, ‖f x p‖^2) + (A x)^2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsFiniteMeasureOnCompacts μ] in
/-- Uniform high-frequency estimate with cutoff η⁻⁴. -/
theorem tail (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (P : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E → Space → ℂ} {A : E → ℝ} {F : E → ℂ}
      {τ : E → ℝ} {k : E → Space} {η : ℝ},
      0 < η → η ≤ 1/2 → (∀ x, ‖x‖ ≤ |τ x| + ‖k x‖) →
      (∀ᵐ x ∂μ, F x = mode P φ (f x) ∧ MemLp (f x) 2 (volume.restrict (closedBall 0 P)) ∧
        Source m P (τ x) (k x) φ (f x) (A x)) →
      Integrable (cost P f A) μ →
      (∫ x in (closedBall (0 : E) (η^4)⁻¹)ᶜ, ‖F x‖^2 ∂μ) ≤ C*η * ∫ x, cost P f A x ∂μ := by
  obtain ⟨C,pC,b⟩ := mode_bound c hm P
  refine ⟨C,pC,?_⟩
  intro f A F τ k η pe le freq g i
  rw [← integral_const_mul]
  have cp : ∀ x, 0 ≤ cost P f A x := fun x =>
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self
    (s := (closedBall (0 : E) (η^4)⁻¹)ᶜ) (μ := μ))
      (Eventually.of_forall fun x => mul_nonneg (by positivity) (cp x)) (i.const_mul (C*η)))
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    (i.const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl,ae_restrict_of_ae g] with x hx h
  have hx' : (η^4)⁻¹ < ‖x‖ := by simpa using hx
  have w := hx'.le.trans (freq x)
  have pa : 0 < |τ x| + ‖k x‖ := (by positivity : 0 < (η^4)⁻¹).trans_le w
  show ‖F x‖^2 ≤ C*η * cost P f A x
  rw [h.1,cost,mul_assoc,mul_add η]
  refine (b pa pe le h.2.1 h.2.2).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) pC)
  calc
    _ ≤ A x ^2 / (η^6*((η^4)⁻¹)^2) := by gcongr
    _ = η^2 * A x^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- Strong convergence of averaged spectra from pointwise convergence and a uniform
L² source budget. The hypotheses are on the difference from the proposed limit. -/
theorem strong (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {f : ℕ → E → Space → ℂ} {A : ℕ → E → ℝ} {F : ℕ → E → ℂ}
    (g : ∀ n, ∀ᵐ x ∂μ, F n x = mode P φ (f n x) ∧
      MemLp (f n x) 2 (volume.restrict (closedBall 0 P)) ∧
      Source m P (τ x) (k x) φ (f n x) (A n x))
    (i : ∀ n, Integrable (cost P (f n) (A n)) μ)
    {M B : ℝ} (bd : ∀ n, (∫ x, cost P (f n) (A n) x ∂μ) ≤ M)
    (l : ∀ n, MemLp (F n) 2 μ)
    (dom : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ B)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖F n x‖^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,pC,b⟩ := tail (μ := μ) c hm P
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le
    (integral_nonneg fun _ => sq_nonneg _)),fun ε pe => ?_⟩
  have u : Tendsto (fun η : ℝ => C*η*M) (𝓝[>] 0) (𝓝 0) := by
    have j : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (j.const_mul C).mul_const M
  have y : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < 1/2 ∧ C*η*M < ε/2 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds, u.eventually (gt_mem_nhds (half_pos pe))] with x a b d
    exact ⟨a,b,d⟩
  obtain ⟨η,he,le,hs⟩ := y.exists
  let D := closedBall (0 : E) (η^4)⁻¹
  have fin : IsFiniteMeasure (μ.restrict D) := ⟨by simp [D,measure_closedBall_lt_top]⟩
  have fi : ∀ n, Integrable (fun x => ‖F n x‖^2) μ :=
    fun n => (memLp_two_iff_integrable_sq_norm (l n).aestronglyMeasurable).mp (l n)
  have low : Tendsto (fun n => ∫ x in D, ‖F n x‖^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ.restrict D)]
    refine tendsto_integral_of_dominated_convergence (fun _ => B^2)
      (fun n => (fi n).aestronglyMeasurable.restrict) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae (dom n)] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · filter_upwards [ae_restrict_of_ae lim] with x hx
      simpa using hx.norm.pow 2
  filter_upwards [low.eventually (gt_mem_nhds (half_pos pe))] with n hn
  rw [← integral_add_compl (show MeasurableSet D from measurableSet_closedBall) (fi n)]
  have h : 0 < η := he
  have j := (b h le.le freq (g n) (i n)).trans
    (mul_le_mul_of_nonneg_left (bd n) (by positivity))
  exact (add_lt_add hn (j.trans_lt hs)).trans_eq (add_halves ε)
