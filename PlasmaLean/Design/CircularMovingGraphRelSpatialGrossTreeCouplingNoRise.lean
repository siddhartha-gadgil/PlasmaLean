/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingComparison

/-! # Support extraction from exponential moments over arbitrary compact state sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {P Q : Measure (State × State)}

/-- A variable on a compactly supported finite law whose positive exponential
moments are uniformly bounded must be nonpositive almost everywhere. -/
theorem no_rise {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (c : IsCompact K) (v : ∀ᵐ z ∂μ, z ∈ K)
    {F : X → ℝ} (a : Continuous F) {M : ℝ}
    (b : ∀ ρ : ℝ, 1 ≤ ρ → (∫ z, Real.exp (ρ * F z) ∂μ) ≤ M) :
    ∀ᵐ z ∂μ, F z ≤ 0 := by
  have j {f : X → ℝ} (f₀ : Continuous f) : Integrable f μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem v]
    exact f₀.continuousOn.integrableOn_compact c
  let G (z : X) := max (F z) 0
  have i : Integrable G μ := j (a.max continuous_const)
  have l : 0 ≤ G := fun z => le_max_right _ _
  have z : (∫ x, G x ∂μ) = 0 := by
    by_contra h
    have k := lt_of_le_of_ne (integral_nonneg l) (Ne.symm h)
    let ρ := max 1 (M / (∫ x, G x ∂μ) + 1)
    have q : 1 ≤ ρ := le_max_left _ _
    have u : 0 < ρ := zero_lt_one.trans_le q
    have e : ρ * (∫ x, G x ∂μ) ≤ M := by
      rw [← integral_const_mul]
      refine le_trans ?_ (b ρ q)
      apply integral_mono (i.const_mul _) (j (by fun_prop))
      intro x
      change ρ * max (F x) 0 ≤ Real.exp (ρ * F x)
      rcases le_total (F x) 0 with t|t
      · rw [max_eq_right t,mul_zero]
        exact (Real.exp_pos _).le
      rw [max_eq_left t]
      linarith only [Real.add_one_le_exp (ρ*F x)]
    have r : M / (∫ x, G x ∂μ) < ρ :=
      (lt_add_one _).trans_le (le_max_right _ _)
    exact (not_lt_of_ge e) ((div_lt_iff₀ k).mp r)
  filter_upwards [(integral_eq_zero_iff_of_nonneg l i).mp z] with x h
  exact (le_max_left _ _).trans (show max (F x) 0 = 0 from h).le

variable (p : Transition.Slab (tests y i) (incoming D y i r s) (outgoing D y i r s)
  (occupied D y i r s) P Q)
include p

/-- The same light-speed support test works simultaneously for endpoints
and for the disintegrated occupation index. -/
theorem score_order (d : Regular D) (l : r ≤ s) {F : State → ℝ} (c : Continuous F)
    (h : ∀ ρ : ℝ, 1 ≤ ρ → ∃ u ∈ tests y i, (∀ z, u.1 z = Real.exp (ρ * F z)) ∧
      Integrable u.2.1 (occupied D y i r s) ∧ (∀ z, u.2.1 z ≤ -u.1 z)) :
    ∀ᵐ z ∂(P+Q), F z.2 ≤ F z.1 := by
  have := p.finite
  have := p.finite_occ
  have k := compact d y i r s
  have v : ∀ᵐ z ∂(P+Q), z ∈ chamber D y i r s ×ˢ chamber D y i r s :=
    ae_add_measure_iff.mpr ⟨endpoints p d l,visits p d l⟩
  have m := no_rise (k.prod k) v ((c.comp continuous_snd).sub (c.comp continuous_fst))
    (M:=(incoming D y i r s).real univ) (by
      intro ρ a
      obtain ⟨u,f,r,g,b⟩ := h ρ a
      exact score_bound p d l c f r g b)
  exact m.mono fun _ w => sub_nonpos.mp w

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
