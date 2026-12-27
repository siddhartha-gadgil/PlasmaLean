/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalLimit

/-! # Strong local L² convergence of physical reaction tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {μ ν : Measure Space} {M : ℝ} {k : Space × Space → ℝ}
    {f g : X → Space → ℝ} {u v : ℕ → X → Space → ℝ}

/-- A genuine local L² limit, recording square integrability at each index
as well as convergence of the squared norm. -/
def SquareLimit (σ : Measure X) (a : ℕ → X → ℝ) (b : X → ℝ) : Prop :=
  (∀ n, Integrable (fun x => ‖(a n - b) x‖^2) σ) ∧
    Tendsto (fun n => ∫ x, ‖(a n - b) x‖^2 ∂σ) atTop (𝓝 0)

/-- Upgrade an L¹ limit under a uniform bound on the differences. -/
theorem square_of_bound {a : ℕ → X → ℝ} {b : X → ℝ} {C : ℝ}
    (i : ∀ n, Integrable (a n - b) σ)
    (w : ∀ n, ∀ᵐ x ∂σ, ‖(a n - b) x‖ ≤ C)
    (l : Tendsto (fun n => normOne σ (a n - b)) atTop (𝓝 0)) :
    SquareLimit σ a b := by
  have j (n) : Integrable (fun x => ‖(a n - b) x‖^2) σ := by
    simp only [sq]
    exact (i n).norm.mul_bdd (i n).norm.aestronglyMeasurable
      ((w n).mono fun _ h => by rwa [norm_norm])
  have cl := l.const_mul C
  rw [mul_zero] at cl
  refine ⟨j, squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _) ?_ cl⟩
  filter_upwards with n
  rw [normOne,← integral_const_mul]
  refine integral_mono_ae (j n) ((i n).norm.const_mul _) ?_
  filter_upwards [w n] with x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

variable [IsFiniteMeasure σ] [SFinite μ] [SFinite ν]
    (r : StrongMoments σ μ u f) (s : StrongMoments σ ν v g)
    (a : ∀ n, Phase σ μ M (u n)) (b : ∀ n, Phase σ ν M (v n))
    (i : Phase σ μ M f) (j : Phase σ ν M g) (pm : 0 ≤ M)
include r s a b i j pm

/-- Strong local L² convergence for the accepted pair observable. -/
theorem StrongMoments.pair_square (h : PairTest k) :
    SquareLimit σ (fun n => localCount μ ν k (u n) (v n)) (localCount μ ν k f g) := by
  obtain ⟨C,d⟩ := h.bounded
  refine square_of_bound (C := C*(M*M) + C*(M*M))
    (fun n => ((a n).count_integrable (b n) h).sub (i.count_integrable j h))
    ?_ (r.pair s a b i j pm h)
  intro n
  filter_upwards [(a n).count_bound (b n) d,i.count_bound j d] with x l m
  exact (norm_sub_le _ _).trans (add_le_add l m)

/-- Applied to any continuous physical observable, with both accepted
incident gates and the exact relativistic rate. -/
theorem StrongMoments.reaction (c q : ℝ) {F : Space × Space → ℝ}
    (m : Continuous F) :
    SquareLimit σ (fun n => localCount μ ν (scaledRate c q * F) (u n) (v n))
      (localCount μ ν (scaledRate c q * F) f g) :=
  r.pair_square s a b i j pm (scaledRate_test c q m)

/-- The two boosted product tests have strong local L² limits at once.
Each test uses the same laboratory kernel as the two removals. -/
theorem StrongMoments.products (c q : ℝ) {φ : Space → ℝ} (cf : Continuous φ) :
    SquareLimit σ
      (fun n => localCount μ ν (scaledRate c q * observe alpha φ) (u n) (v n))
      (localCount μ ν (scaledRate c q * observe alpha φ) f g) ∧
    SquareLimit σ
      (fun n => localCount μ ν (scaledRate c q * observe neutron φ) (u n) (v n))
      (localCount μ ν (scaledRate c q * observe neutron φ) f g) :=
  ⟨r.reaction s a b i j pm c q (observe_continuous products_continuous.1 cf),
    r.reaction s a b i j pm c q (observe_continuous products_continuous.2 cf)⟩

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
