/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalPhase

/-! # Uniform local hazard convergence from fixed compact tests -/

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
    {μ : Measure Space} {f g : X → Space → ℝ}
    {u : ℕ → X → Space → ℝ} {M : ℝ} {k : Space × Space → ℝ}

/-- Error in a finite family of sections, measured at one space-time point. -/
def sectionError (μ : Measure Space) (k : Space × Space → ℝ) (s : Finset Space)
    (f g : X → Space → ℝ) (x : X) :=
  ∑ y ∈ s, ‖hazard μ k (f x) y - hazard μ k (g x) y‖

/-- The finite-section error is integrable and its integral is the sum of
the ordinary L¹ errors of finitely many fixed momentum averages. -/
theorem section_integral [IsFiniteMeasure σ] [SFinite μ]
    (a : Phase σ μ M f) (b : Phase σ μ M g) (h : PairTest k) (s : Finset Space) :
    Integrable (sectionError μ k s f g) σ ∧
    (∫ x, sectionError μ k s f g x ∂σ) =
      ∑ y ∈ s, normOne σ (average μ (fun p => k (y,p)) f -
        average μ (fun p => k (y,p)) g) := by
  have i (y : Space) : Integrable (fun x => ‖hazard μ k (f x) y - hazard μ k (g x) y‖) σ := by
    obtain ⟨c,d⟩ := h.section_test y
    exact ((a.average_integrable c d).sub (b.average_integrable c d)).norm
  exact ⟨integrable_finsetSum s (fun y _ => i y),integral_finsetSum s (fun y _ => i y)⟩

/-- Each fixed finite error tends to zero. Only single-particle averages
are assumed to converge, with no product convergence input. -/
theorem StrongMoments.sections [IsFiniteMeasure σ] [SFinite μ]
    (r : StrongMoments σ μ u f) (a : ∀ n, Phase σ μ M (u n)) (b : Phase σ μ M f)
    (h : PairTest k) (s : Finset Space) :
    Tendsto (fun n => ∫ x, sectionError μ k s (u n) f x ∂σ) atTop (𝓝 0) := by
  simp_rw [fun n => (section_integral (a n) b h s).2]
  have e := tendsto_finsetSum s (fun y _ => r _
    (h.section_test y).1 (h.section_test y).2)
  simpa only [Finset.sum_const_zero] using e

/-- A small integrable envelope controls the whole family of incident
hazards simultaneously. This avoids any choice of maximizing momentum. -/
theorem StrongMoments.hazard_envelope [IsFiniteMeasure σ] [SFinite μ]
    (r : StrongMoments σ μ u f) (a : ∀ n, Phase σ μ M (u n)) (b : Phase σ μ M f)
    (h : PairTest k) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ n in atTop, ∃ D : X → ℝ, Integrable D σ ∧ (∫ x, D x ∂σ) < ε ∧
      ∀ᵐ x ∂σ, ∀ p, ‖hazard μ k (u n x) p - hazard μ k (f x) p‖ ≤ D x := by
  let C := σ.real univ * (M+M)
  let δ := ε / (1 + |C|)
  have pd : 0 < δ := by unfold δ; positivity
  have small : σ.real univ * (δ*M + δ*M) < ε := by
    calc
      _ = δ*C := by unfold C; ring
      _ < δ*(1+|C|) := by
        apply mul_lt_mul_of_pos_left _ pd
        linarith only [le_abs_self C]
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨s,w⟩ := h.finite_sections (μ := μ) (M := M) pd
  have l := r.sections a b h s
  filter_upwards [(tendsto_order.mp l).2 _ (sub_pos.mpr small)] with n hn
  have i := (section_integral (a n) b h s).1
  refine ⟨fun x => δ*M + δ*M + sectionError μ k s (u n) f x,
    (integrable_const _).add i,?_,?_⟩
  · rw [integral_add (integrable_const _) i,integral_const,smul_eq_mul]
    exact lt_sub_iff_add_lt'.mp hn
  · filter_upwards [(a n).box,b.box] with x i j
    exact w i.1 j.1 i.2 j.2

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
