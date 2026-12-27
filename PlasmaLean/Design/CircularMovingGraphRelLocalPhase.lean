/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalSections

/-! # Local strong convergence of momentum averages -/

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
    {μ ν : Measure Space} {f g : X → Space → ℝ} {M : ℝ}
    {k : Space × Space → ℝ}

/-- A local phase density on a space-time region. It suffices to bound the
integral norm in momentum for almost every base point. -/
structure Phase (σ : Measure X) (μ : Measure Space) (M : ℝ) (f : X → Space → ℝ) : Prop where
  joint : Measurable (Function.uncurry f)
  box : ∀ᵐ x ∂σ, Integrable (f x) μ ∧ normOne μ (f x) ≤ M

/-- A spatially varying momentum average. -/
def average (μ : Measure Space) (φ : Space → ℝ) (f : X → Space → ℝ) (x : X) :=
  ∫ p, φ p * f x p ∂μ

/-- Convergence of compact momentum averages in local L¹ of space-time.
The measure σ may be any finite restriction of space-time volume. -/
def StrongMoments (σ : Measure X) (μ : Measure Space)
    (u : ℕ → X → Space → ℝ) (f : X → Space → ℝ) :=
  ∀ φ : Space → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => normOne σ (average μ φ (u n) - average μ φ f)) atTop (𝓝 0)

/-- Local momentum averages are measurable. -/
theorem Phase.average_measurable [SFinite μ] (a : Phase σ μ M f)
    {φ : Space → ℝ} (c : Continuous φ) : Measurable (average μ φ f) := by
  have m : StronglyMeasurable (Function.uncurry (fun x p => φ p * f x p)) :=
    ((c.measurable.comp measurable_snd).mul a.joint).stronglyMeasurable
  exact (m.integral_prod_right (ν := μ)).measurable

/-- The local mass bound makes the traced average integrable. -/
theorem Phase.average_integrable [IsFiniteMeasure σ] [SFinite μ] (a : Phase σ μ M f)
    {φ : Space → ℝ} (c : Continuous φ) (s : HasCompactSupport φ) :
    Integrable (average μ φ f) σ := by
  obtain ⟨C,b⟩ := s.exists_bound_of_continuous c
  have pos := (norm_nonneg _).trans (b 0)
  refine Integrable.of_bound (a.average_measurable c).aestronglyMeasurable (C*M) ?_
  filter_upwards [a.box] with x h
  have d : BoundedPair (fun p => φ p.2) C :=
    ⟨c.measurable.comp measurable_snd, fun p => b p.2⟩
  exact (d.hazard_bound h.1 0).trans (mul_le_mul_of_nonneg_left h.2 pos)

/-- A local weighted count at each space-time point. -/
def localCount (μ ν : Measure Space) (k : Space × Space → ℝ) (f g : X → Space → ℝ)
    (x : X) := count μ ν k (f x) (g x)

/-- Measurability of the finite-angle and incident pair tests. -/
theorem Phase.count_measurable [SFinite μ] [SFinite ν]
    (a : Phase σ μ M f) (b : Phase σ ν M g) (h : PairTest k) :
    Measurable (localCount μ ν k f g) := by
  have i : Measurable (fun z : X × (Space × Space) => f z.1 z.2.1) :=
    a.joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have j : Measurable (fun z : X × (Space × Space) => g z.1 z.2.2) :=
    b.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have m : StronglyMeasurable (Function.uncurry (fun x => pairDensity k (f x) (g x))) :=
    ((h.cont.measurable.comp measurable_snd).mul (i.mul j)).stronglyMeasurable
  exact (m.integral_prod_right (ν := μ.prod ν)).measurable

/-- Uniform local count bound for two possibly signed densities. -/
theorem Phase.count_bound [SFinite μ] [SFinite ν]
    (a : Phase σ μ M f) (b : Phase σ ν M g) {C : ℝ} (h : BoundedPair k C) :
    ∀ᵐ x ∂σ, ‖localCount μ ν k f g x‖ ≤ C * (M*M) := by
  filter_upwards [a.box,b.box] with x i j
  have p : 0 ≤ normOne μ (f x) := integral_nonneg fun _ => norm_nonneg _
  have q : 0 ≤ normOne ν (g x) := integral_nonneg fun _ => norm_nonneg _
  refine (norm_integral_le_integral_norm _).trans ((h.norm i.1 j.1).trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul i.2 j.2 q (p.trans i.2))
    ((norm_nonneg _).trans (h.bound 0))

/-- Integrability in space-time of all localized pair tests. -/
theorem Phase.count_integrable [IsFiniteMeasure σ] [SFinite μ] [SFinite ν]
    (a : Phase σ μ M f) (b : Phase σ ν M g) (h : PairTest k) :
    Integrable (localCount μ ν k f g) σ := by
  obtain ⟨_,d⟩ := h.bounded
  exact Integrable.of_bound (a.count_measurable b h).aestronglyMeasurable _
    (a.count_bound b d)

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
