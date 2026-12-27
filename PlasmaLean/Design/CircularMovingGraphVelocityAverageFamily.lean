/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageRestore
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Common subsequence for countable momentum tests -/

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




private theorem cp_range {X : Type} [MetricSpace X] [CompleteSpace X] {f : ℕ → X}
    (sub : ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g, Tendsto (f ∘ z ∘ r) atTop (𝓝 g)) :
    IsCompact (closure (range f)) := by
  have small : ∀ ε : ℝ, 0 < ε → ∀ z : ℕ → ℕ, ∃ i j, i < j ∧ dist (f (z j)) (f (z i)) < ε := by
    intro ε pe z
    obtain ⟨r,hr,g,hg⟩ := sub z
    obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε pe
    exact ⟨r N,r (N+1),hr (by omega),h (N+1) (by omega) N le_rfl⟩
  have tb : TotallyBounded (range f) := by
    rw [Metric.totallyBounded_iff]
    intro ε pe
    by_contra h
    push Not at h
    have y : ∀ t : Set ℕ, t.Finite → ∃ j, ∀ i ∈ t, ε ≤ dist (f j) (f i) := by
      intro t ht
      obtain ⟨_,⟨j,rfl⟩,b⟩ := Set.not_subset.mp (h _ (ht.image f))
      refine ⟨j,fun i hi => le_of_not_gt fun l => b ?_⟩
      exact mem_iUnion₂.mpr ⟨f i,mem_image_of_mem _ hi,l⟩
    obtain ⟨z,hz⟩ := seq_of_forall_finite_exists y
    obtain ⟨i,j,lt,d⟩ := small ε pe z
    exact d.not_ge (hz j _ (mem_image_of_mem z lt))
  have cp : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨tb.closure,isClosed_closure.isComplete⟩
  exact cp

theorem common {X J : Type} [MetricSpace X] [CompleteSpace X] [Countable J]
    {f : ℕ → J → X}
    (sub : ∀ j, ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g,
      Tendsto (fun n => f (z (r n)) j) atTop (𝓝 g)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : J → X, ∀ j,
      Tendsto (fun n => f (r n) j) atTop (𝓝 (g j)) := by
  have c := isCompact_pi_infinite (fun j => cp_range (f := fun n => f n j) (sub j))
  obtain ⟨g,_,r,hr,t⟩ := c.tendsto_subseq (x := f) (fun n j =>
    subset_closure (mem_range_self n))
  exact ⟨r,hr,g,tendsto_pi_nhds.mp t⟩


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem common_integral {J : Type} [Countable J] {μ : Measure E}
    {f : ℕ → J → E → ℂ} (l : ∀ n j, MemLp (f n j) 2 μ)
    (sub : ∀ j, ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Lp ℂ 2 μ,
      Tendsto (fun n => ∫ x, ‖f (z (r n)) j x - g x‖^2 ∂μ) atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : J → Lp ℂ 2 μ, ∀ j,
      Tendsto (fun n => ∫ x, ‖f (r n) j x - g j x‖^2 ∂μ) atTop (𝓝 0) := by
  let F := fun n j => (l n j).toLp _
  have d : ∀ n j (g : Lp ℂ 2 μ), dist (F n j) g ^2 = ∫ x, ‖f n j x - g x‖^2 ∂μ := by
    intro n j g
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F n j) g,(l n j).coeFn_toLp] with x h₁ h₂
    simp only [real_inner_self_eq_norm_sq,h₁,Pi.sub_apply,F,h₂]
  have w : ∀ j, ∀ z : ℕ → ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g,
      Tendsto (fun n => F (z (r n)) j) atTop (𝓝 g) := by
    intro j z
    obtain ⟨r,hr,g,h⟩ := sub j z
    refine ⟨r,hr,g,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simp_rw [← d] at h
    simpa [Real.sqrt_sq] using h.sqrt
  obtain ⟨r,hr,g,t⟩ := common w
  exact ⟨r,hr,g,fun j => by simpa only [d,zero_pow (by norm_num : 2 ≠ 0)] using
    (tendsto_iff_dist_tendsto_zero.mp (t j)).pow 2⟩

variable {v : Space → E} {ρ : ℝ → ℝ} {χ : E → ℂ} {B P : ℝ}

/-- A common strong subsequence for any countable set of smooth observables. -/
theorem family_compact {J : Type} [Countable J] {φ : J → Space → ℝ} {m : ℝ} (hm : 0 < m)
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
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : J → Lp ℂ 2 (volume : Measure E), ∀ j,
      Tendsto (fun n => ∫ x, ‖χ x * observe P (φ j) (u (z n)) x - g j x‖^2) atTop (𝓝 0) := by
  obtain ⟨M,bd⟩ := cutoff_bound cv c kc P B pB
  have bu := fun n => (bd (bf n) (ab n)).1
  have iu := fun n => (bu n).global kc (fun w hw => by
    simp [localize,image_eq_zero_of_notMem_tsupport hw])
  refine common_integral (f := fun n j x => χ x * observe P (φ j) (u n) x) ?_ ?_
  · intro n j
    obtain ⟨_,y⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
      (cf j).continuous.continuousOn
    have eq : ∀ x, observe P (φ j) (localize χ (u n)) x = χ x * observe P (φ j) (u n) x := by
      intro x
      simp only [observe,mode,localize,Complex.real_smul,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
    simp_rw [← eq]
    exact (observe_bound (bu n).1 (cf j).continuous y (iu n).1 (iu n).2.1).2.1
  · intro j z
    exact full_compact (u := u ∘ z) (a := a ∘ z) (h := h ∘ z) (P := P) (φ := φ j)
      hm ct pr (cf j) sym freq cv c kc sub (fun n => ph (z n)) pB (fun n => bf (z n))
      (fun n => ab (z n)) (fun n => law (z n) j)
