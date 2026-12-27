/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationary

/-! # Prefix test equation for a rotating homogeneous species -/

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

/-- A scalar weak balance, including both endpoints and every prefix. -/
structure PrefixEquation (Y R : ℝ → ℝ) : Prop where
  trace : ContinuousOn Y (Icc 0 10)
  source : ContinuousOn R (Icc 0 10)
  equation : ∀ t ∈ Icc (0:ℝ) 10, Y t = Y 0 + ∫ s in (0:ℝ)..t, R s

namespace PrefixEquation

variable {Y R Y' R' : ℝ → ℝ}

/-- Integrating a derivative on the open pulse gives the full prefix balance. -/
theorem of_deriv (y : ContinuousOn Y (Icc 0 10)) (r : ContinuousOn R (Icc 0 10))
    (d : ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (R t) t) : PrefixEquation Y R := by
  refine ⟨y,r,fun t h => ?_⟩
  have sub : Icc 0 t ⊆ Icc (0:ℝ) 10 := Icc_subset_Icc_right h.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1 (y.mono sub)
    (fun s hs => d s ⟨hs.1,hs.2.trans_le h.2⟩)
    ((r.mono sub).intervalIntegrable_of_Icc h.1)]
  ring

/-- Only the values of the laws and sources on the physical pulse matter. -/
theorem congr (p : PrefixEquation Y R)
    (y : EqOn Y' Y (Icc 0 10)) (r : EqOn R' R (Icc 0 10)) :
    PrefixEquation Y' R' := by
  refine ⟨p.trace.congr y,p.source.congr r,fun t h => ?_⟩
  rw [y h,y (left_mem_Icc.mpr (by norm_num)),p.equation _ h]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.1]
  exact r.symm.mono (Icc_subset_Icc_right h.2)

/-- The weak prefix law differentiates at every interior time. -/
theorem derivative (p : PrefixEquation Y R) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 10) :
    HasDerivAt Y (R t) t := by
  have i : IntervalIntegrable R volume 0 t :=
    (p.source.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have n := Icc_mem_nhds ht.1 ht.2
  have m : StronglyMeasurableAtFilter R (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (p.source.mono Ioo_subset_Icc_self) t ht
  refine ((intervalIntegral.integral_hasDerivAt_right i m
    (p.source.continuousAt n)).const_add (Y 0)).congr_of_eventuallyEq ?_
  exact eventually_of_mem n p.equation

end PrefixEquation

/-- A homogeneous species with its full local source tested against every
continuous function of momentum. All laws are per initial electron. -/
structure SpeciesEquation (ρ : ℝ → Measure Space) (m : ℝ)
    (Q : (Space → ℝ) → ℝ → ℝ) : Prop where
  rotation : ∀ t ∈ Icc (0:ℝ) 10, RotationLaw (ρ t) m
  evolution : ∀ f : Space → ℝ, Continuous f →
    PrefixEquation (fun t => ∫ p, f p ∂ρ t) (Q f)

variable {ρ : ℝ → Measure Space} {m : ℝ} {Q : (Space → ℝ) → ℝ → ℝ}

/-- The complete homogeneous momentum equation. Fields and rates may vary
with time. The two transport integrals vanish separately at each instant. -/
theorem SpeciesEquation.weak (e : SpeciesEquation ρ m Q) (q : ℝ)
    (B : ℝ → Space) {ν : ℝ → Space → ℝ} (r : ∀ t ∈ Icc (0:ℝ) 10, AngularRate (ν t))
    {f : Space → ℝ} (c : ContDiff ℝ 2 f) :
    PrefixEquation (fun t => ∫ p, f p ∂ρ t)
      (fun t => (∫ p, rotationTest m q (B t) (ν t) f p ∂ρ t) + Q f t) := by
  refine (e.evolution f c.continuous).congr (fun _ _ => rfl) ?_
  intro t ht
  simp only [((e.rotation t ht).combined q (B t) (r t ht) c).2,zero_add]

/-- Extension of a continuous test as a bounded measurable test on the
common momentum ball. The original function is used in all final equations. -/
theorem bounded_extension {f : Space → ℝ} (c : Continuous f) :
    ∃ (F : Space → ℝ) (C : ℝ), Measurable F ∧ (∀ p, ‖F p‖ ≤ C) ∧
      ∀ p, ‖p‖ < momentumCap → F p = f p := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) momentumCap).exists_bound_of_continuousOn
    c.continuousOn
  let s := ball (0:Space) momentumCap
  refine ⟨s.indicator f,max 0 C,c.measurable.indicator measurableSet_ball,?_,
    fun p h => indicator_of_mem (mem_ball_zero_iff.mpr h) _⟩
  intro p
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp]
    exact le_max_of_le_right (b p (ball_subset_closedBall hp))
  · simp [indicator_of_notMem hp]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
