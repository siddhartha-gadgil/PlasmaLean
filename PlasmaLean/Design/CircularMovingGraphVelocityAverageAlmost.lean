/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageFamily
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Almost everywhere convergence along one subsequence -/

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




omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem extract {μ : Measure E} {f : ℕ → ℕ → E → ℂ} {g : ℕ → Lp ℂ 2 μ}
    (l : ∀ n j, MemLp (f n j) 2 μ)
    (h : ∀ j, Tendsto (fun n => ∫ x, ‖f n j x - g j x‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => f (r n) j x) atTop (𝓝 (g j x)) := by
  let F := fun n j => (l n j).toLp _ - g j
  have sq : ∀ n j, ‖F n j‖ ^2 = ∫ x, ‖f n j x - g j x‖^2 ∂μ := by
    intro n j
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((l n j).toLp _) (g j),(l n j).coeFn_toLp] with x h₁ h₂
    simp only [real_inner_self_eq_norm_sq,F,h₁,Pi.sub_apply,h₂]
  have t : ∀ j, Tendsto (fun n => ‖F n j‖) atTop (𝓝 0) := by
    simp_rw [← sq] at h
    exact fun j => by simpa [Real.sqrt_sq] using (h j).sqrt
  have u : ∀ n : ℕ, ∀ᶠ k in atTop, ∀ j ∈ Finset.range (n+1), ‖F k j‖ < (1/2:ℝ)^n :=
    fun n => (Finset.eventually_all _).mpr fun j _ => (t j).eventually (gt_mem_nhds (by positivity))
  obtain ⟨r,hr,b⟩ := extraction_forall_of_eventually u
  refine ⟨r,hr,ae_all_iff.mpr fun j => ?_⟩
  have a : Summable (fun n => ‖F (r n) j‖) := by
    apply Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [norm_norm]
    exact (b n j (Finset.mem_range.mpr (by omega))).le
  have q := (tsum_eNorm_ne_top_iff_summable_norm (f := fun n => F (r n) j)).mpr a
  simp_rw [Lp.eNorm_def] at q
  have y : ∀ᵐ x ∂μ, ∀ n, F (r n) j x = f (r n) j x - g j x := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [Lp.coeFn_sub ((l (r n) j).toLp _) (g j),(l (r n) j).coeFn_toLp] with x a b
    simp only [F,a,Pi.sub_apply,b]
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2) q,y]
    with x hx hy
  simp_rw [hy] at hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero
variable {v : Space → E} {ρ : ℝ → ℝ} {χ : E → ℂ} {B P : ℝ}

/-- A common strong subsequence for any countable set of smooth observables. -/
theorem family_ae {φ : ℕ → Space → ℝ} {m : ℝ} (hm : 0 < m)
    (ct : ContinuousOn ρ (Ioi 0)) (pr : ∀ r > 0, 0 ≤ ρ r)
    (cf : ∀ j, ContDiff ℝ ∞ (φ j))
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    (cv : Continuous v) (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {U : Set E} (sub : tsupport χ ⊆ U)
    {u : ℕ → E × Space → ℂ} {a : ℕ → Channel → E × Space → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n) (pB : 0 ≤ B)
    (bf : ∀ n, BoundedBox χ P B (u n)) (ab : ∀ n j, BoundedBox χ P B (a n j))
    (law : ∀ n j, InteriorLaw U P (φ j) v (u n) (a n) ρ (h n)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : ℕ → Lp ℂ 2 (volume : Measure E),
      (∀ j,
      Tendsto (fun n => ∫ x, ‖χ x * observe P (φ j) (u (z n)) x - g j x‖^2) atTop (𝓝 0)) ∧
      ∀ᵐ x ∂volume, ∀ j, Tendsto (fun n => χ x * observe P (φ j) (u (z n)) x) atTop (𝓝 (g j x)) := by
  obtain ⟨M,bd⟩ := cutoff_bound cv c kc P B pB
  have bu := fun n => (bd (bf n) (ab n)).1
  have iu := fun n => (bu n).global kc (fun w hw => by
    simp [localize,image_eq_zero_of_notMem_tsupport hw])
  obtain ⟨z,hz,g,t⟩ := family_compact hm ct pr cf sym freq cv c kc sub ph pB bf ab law
  have l : ∀ n j, MemLp (fun x => χ x * observe P (φ j) (u (z n)) x) 2 := by
    intro n j
    obtain ⟨_,y⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
      (cf j).continuous.continuousOn
    have eq : ∀ x, observe P (φ j) (localize χ (u (z n))) x = χ x * observe P (φ j) (u (z n)) x := by
      intro x
      simp only [observe,mode,localize,Complex.real_smul,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
    simp_rw [← eq]
    exact (observe_bound (bu (z n)).1 (cf j).continuous y (iu _).1 (iu _).2.1).2.1
  obtain ⟨r,hr,ae⟩ := extract (f := fun n j x => χ x * observe P (φ j) (u (z n)) x) l t
  exact ⟨z ∘ r,hz.comp hr,g,fun j => (t j).comp hr.tendsto_atTop,ae⟩
