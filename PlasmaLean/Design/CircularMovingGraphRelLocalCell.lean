/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLocalHomogeneous

/-! # The physical collision integral on an actual homogeneous cell -/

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

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- Event observables evaluated from the actual two fuel measures. -/
def cellTest (t : ℝ) :=
  reaction (z.deuterons t) (z.tritons t) c (0.01*N)

/-- The local count agrees with the exact calibrated event history. -/
theorem cell_count (h : t ∈ Icc (0:ℝ) 10) :
    cellTest z t (fun _ => 1) = (rates z.fit a.ht z.d).rate t := by
  rw [cellTest,reaction_eq z h measurable_const]
  simp only [Zone.eventTest,Burn.spent,Function.comp_apply,one_mul]
  rfl

/-- The two tested losses and the two angularly averaged product gains
of the homogeneous reference all use one common physical pair integral. -/
theorem cell_sources (h : t ∈ Icc (0:ℝ) 10) {φ : Space → ℝ} (m : Measurable φ) :
    z.deuteronSource φ t = -cellTest z t (fun p => φ p.1) ∧
    z.tritonSource φ t = -cellTest z t (fun p => φ p.2) ∧
    z.fastSource φ t = cellTest z t (observe alpha φ) - 3 * ∫ p, φ p ∂z.helium t ∧
    z.neutralSource φ t = cellTest z t (observe neutron φ) := by
  unfold cellTest
  have d : Measurable (fun p : Space × Space => φ p.1) := m.comp measurable_fst
  have tr : Measurable (fun p : Space × Space => φ p.2) := m.comp measurable_snd
  rw [reaction_eq z h d,reaction_eq z h tr,
    reaction_eq z h (observe_measurable products_continuous.1 m),
    reaction_eq z h (observe_measurable products_continuous.2 m)]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- An arbitrary continuous observable of the incident pair defines an
integrable reaction test on each finite physical population. -/
theorem reaction_integrable {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c q : ℝ) {F : Space × Space → ℝ} (m : Continuous F) :
    Integrable (fun p => scaledRate c q p * F p) (μ.prod ν) := by
  have b : HasCompactSupport (accepted c * F) := (accepted_compact c).mul_right
  have r := (accepted_smooth c).continuous.mul m
  obtain ⟨C,w⟩ := b.exists_bound_of_continuous r
  have j := Integrable.of_bound (μ := μ.prod ν) r.aestronglyMeasurable C (ae_of_all _ w)
  simp only [scaledRate,mul_assoc]
  exact j.const_mul _

/-- The closed-pulse physical pair tests are genuine finite integrals. -/
theorem cell_integrable (h : t ∈ Icc (0:ℝ) 10)
    {F : Space × Space → ℝ} (m : Continuous F) :
    Integrable (fun p => scaledRate c (0.01*N) p * F p)
      ((z.deuterons t).prod (z.tritons t)) := by
  have := (z.fuel_rotation h).1.finite
  have := (z.fuel_rotation h).2.finite
  exact reaction_integrable _ _ m

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
