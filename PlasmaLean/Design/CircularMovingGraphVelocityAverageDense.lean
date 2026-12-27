/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageAlmost
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import PlasmaLean.Design.CircularMovingGraphRelLocalPhase
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Determining smooth observables -/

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





/-- One determining family on a fixed momentum cap, independent of the sequence. -/
theorem determining (P : ℝ) :
    ∃ ψ : ℕ → Space → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
      ∀ φ : Space → ℝ, Continuous φ → ∀ ε : ℝ, 0 < ε → ∃ j, ∀ p ∈ closedBall (0 : Space) P,
        ‖φ p - ψ j p‖ < ε := by
  let K := closedBall (0 : Space) P
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := {f : C(K,ℝ) | ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ ∀ x : K, f x = g x}
  have : Nonempty T := ⟨⟨0,fun _ => 0,contDiff_const,fun _ => rfl⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq T
  choose ψ c h using (fun j => show ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧
    ∀ x : K, (u j).val x = g x from (u j).property)
  refine ⟨ψ,c,fun φ v ε pe => ?_⟩
  obtain ⟨g,d,b,_⟩ := v.exists_contDiff_approx ⊤ continuous_const (fun _ => half_pos pe)
  let z : T := ⟨⟨fun x => g x,d.continuous.comp continuous_subtypeVal⟩,g,d,fun _ => rfl⟩
  obtain ⟨j,hj⟩ := hu.exists_dist_lt z (half_pos pe)
  refine ⟨j,fun p hp => ?_⟩
  rw [← dist_eq_norm]
  have t := (ContinuousMap.dist_apply_le_dist (f := z.val) (g := (u j).val) ⟨p,hp⟩).trans_lt hj
  rw [h] at t
  exact (dist_triangle _ (g p) _).trans_lt ((add_lt_add (by rw [dist_comm]; exact b p)
    t).trans_eq (add_halves _))
open Kernel.Local

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {P M : ℝ}
  {u : ℕ → X → Space → ℝ} {f : X → Space → ℝ} {φ ψ : Space → ℝ}

omit [MeasurableSpace X] in
theorem cap_bound {x : X} (a : Integrable (f x) (ν P) ∧ normOne (ν P) (f x) ≤ M)
    {D : ℝ} (pD : 0 ≤ D) (b : ∀ p ∈ closedBall (0 : Space) P, ‖φ p‖ ≤ D) :
    ‖Kernel.Local.average (ν P) φ f x‖ ≤ D * M := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.2 pD)
  rw [normOne,← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun p => norm_nonneg _)
    (a.1.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (b p hp) (norm_nonneg _)

omit [MeasurableSpace X] in
theorem cap_sub {x : X} (a : Integrable (f x) (ν P) ∧ normOne (ν P) (f x) ≤ M)
    (c : Continuous φ) (d : Continuous ψ)
    {D : ℝ} (pD : 0 ≤ D) (b : ∀ p ∈ closedBall (0 : Space) P, ‖φ p - ψ p‖ < D) :
    dist (Kernel.Local.average (ν P) φ f x) (Kernel.Local.average (ν P) ψ f x) ≤ D * M := by
  have y : ∀ g : Space → ℝ, Continuous g → Integrable (fun p => g p * f x p) (ν P) := by
    intro g cg
    obtain ⟨A,h⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn cg.continuousOn
    exact a.1.bdd_mul (c := A) cg.aestronglyMeasurable ((ae_restrict_mem measurableSet_closedBall).mono h)
  have t := cap_bound (φ := φ-ψ) a pD (fun p hp => (b p hp).le)
  simp only [Kernel.Local.average,Pi.sub_apply,sub_mul,integral_sub (y φ c) (y ψ d)] at t
  exact (dist_eq_norm ..).trans_le t

theorem extend_family {d : ℕ → Space → ℝ} (smooth : ∀ j, ContDiff ℝ ∞ (d j))
    (dense : ∀ φ : Space → ℝ, Continuous φ → ∀ ε : ℝ, 0 < ε → ∃ j, ∀ p ∈ closedBall (0 : Space) P,
        ‖φ p - d j p‖ < ε)
    (a : ∀ n, Phase μ (ν P) M (u n)) (b : Phase μ (ν P) M f)
    (t : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => Kernel.Local.average (ν P) (d j) (u n) x) atTop
      (𝓝 (Kernel.Local.average (ν P) (d j) f x))) :
    ∀ᵐ x ∂μ, ∀ φ : Space → ℝ, Continuous φ → Tendsto (fun n => Kernel.Local.average (ν P) φ (u n) x)
      atTop (𝓝 (Kernel.Local.average (ν P) φ f x)) := by
  filter_upwards [t,b.box,ae_all_iff.mpr (fun n => (a n).box)] with x tx bx ax
  intro φ c
  rw [Metric.tendsto_nhds]
  intro ε pe
  let δ := ε / (3*(|M|+1))
  have pd : 0 < δ := by unfold δ; positivity
  have sm : δ*M < ε/3 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self M) pe.le]
  obtain ⟨j,hj⟩ := dense φ c δ pd
  filter_upwards [Metric.tendsto_nhds.mp (tx j) (ε/3) (by positivity)] with n hn
  have y := (cap_sub (ax n) c (smooth j).continuous pd.le hj).trans_lt sm
  have z := (cap_sub bx c (smooth j).continuous pd.le hj).trans_lt sm
  rw [dist_comm] at z
  exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add y hn) z).trans_eq (by ring))

variable [IsFiniteMeasure μ]

theorem identify {g : X → ℝ} (i : Integrable g μ) (c : Continuous φ)
    (a : ∀ n, Phase μ (ν P) M (u n)) (b : Phase μ (ν P) M f)
    (t : ∀ᵐ x ∂μ, Tendsto (fun n => Kernel.Local.average (ν P) φ (u n) x) atTop (𝓝 (g x)))
    (weak : ∀ S : Set X, MeasurableSet S → Tendsto
      (fun n => ∫ x in S, Kernel.Local.average (ν P) φ (u n) x ∂μ) atTop
        (𝓝 (∫ x in S, Kernel.Local.average (ν P) φ f x ∂μ))) :
    g =ᵐ[μ] Kernel.Local.average (ν P) φ f := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn c.continuousOn
  have y : ∀ n, ∀ᵐ x ∂μ, ‖Kernel.Local.average (ν P) φ (u n) x‖ ≤ |C| * M :=
    fun n => (a n).box.mono fun _ hx => cap_bound hx (abs_nonneg _) (fun p hp =>
      (h p hp).trans (le_abs_self _))
  have j : Integrable (Kernel.Local.average (ν P) φ f) μ :=
    Integrable.of_bound (b.average_measurable c).aestronglyMeasurable (|C| * M)
      (b.box.mono fun _ hx => cap_bound hx (abs_nonneg _) (fun p hp =>
        (h p hp).trans (le_abs_self _)))
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i j (fun S hS _ => ?_)
  exact tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (fun n => ((a n).average_measurable c).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_restrict_of_ae (y n)) (ae_restrict_of_ae t)) (weak S hS)

theorem moments (a : ∀ n, Phase μ (ν P) M (u n)) (b : Phase μ (ν P) M f)
    (lim : ∀ᵐ x ∂μ, ∀ φ : Space → ℝ, Continuous φ →
      Tendsto (fun n => Kernel.Local.average (ν P) φ (u n) x) atTop
        (𝓝 (Kernel.Local.average (ν P) φ f x))) (φ : Space → ℝ) (c : Continuous φ) (k : ℕ) (pk : 0 < k) :
    Tendsto (fun n => ∫ x, ‖Kernel.Local.average (ν P) φ (u n) x -
      Kernel.Local.average (ν P) φ f x‖^k ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn c.continuousOn
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (|C| * M + |C| * M)^k)
    (fun n => ((((a n).average_measurable c).sub (b.average_measurable c)).norm.pow_const
      k).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [(a n).box,b.box] with x hx hy
    rw [Real.norm_eq_abs,abs_pow,abs_norm]
    have u := fun p hp => (h p hp).trans (le_abs_self _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add
      (cap_bound hx (abs_nonneg _) u) (cap_bound hy (abs_nonneg _) u))) _
  · filter_upwards [lim] with x hx
    simpa [pk.ne'] using ((hx φ c).sub_const (Kernel.Local.average (ν P) φ f x)).norm.pow k
