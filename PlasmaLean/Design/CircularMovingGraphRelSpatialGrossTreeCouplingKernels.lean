/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingDisintegrate

/-! # Lifting coupled generator tests to measurable conditional kernels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition

open ProbabilityTheory
open scoped ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A B M : Measure X} {P Q : Measure (X × X)}

/-- Disintegrating both finite laws against the same input gives one
Markov kernel of endpoints and one finite kernel of occupation. -/
theorem Slab.kernels [Nonempty X] [StandardBorelSpace X] [IsFiniteMeasure A]
    {T : Tests X} (p : Slab T A B M P Q) {c : ℝ≥0∞} (u : c ≠ ⊤)
    (h : Q.map Prod.fst ≤ c • A) :
    ∃ K L : Kernel X X, IsMarkovKernel K ∧ IsFiniteKernel L ∧
      (∀ x, L x univ ≤ c) ∧ A ⊗ₘ K = P ∧ A ⊗ₘ L = Q := by
  have := p.finite
  have := p.finite_occ
  obtain ⟨L,m,b,e⟩ := disintegrate u h
  refine ⟨P.condKernel,L,inferInstance,m,b,?_,e⟩
  rw [← p.initial]
  exact Measure.disintegrate _ _

variable [IsFiniteMeasure A] {K : Kernel X X} [IsFiniteKernel K]
    {f : X → ℝ}

/-- An integrable endpoint observation is conditionally integrable, with
an integrable mean as a function of the initial state. -/
theorem kernel_integrable (m : A ⊗ₘ K = P) (j : P.map Prod.snd = B) (h : Integrable f B) :
    (∀ᵐ x ∂A, Integrable f (K x)) ∧ Integrable (fun x => ∫ z, f z ∂K x) A := by
  have e : K ∘ₘ A = B := (Measure.snd_compProd A K).symm.trans
    ((congrArg Measure.snd m).trans j)
  rw [← e] at h
  refine ⟨Measure.ae_integrable_of_integrable_comp h,?_⟩
  rw [Measure.comp_eq_comp_const_apply] at h
  exact h.integral_comp

/-- Restricting the initial variable commutes with conditional integration. -/
theorem kernel_set (m : A ⊗ₘ K = P) (j : P.map Prod.snd = B)
    (h : Integrable f B) {U : Set X} (v : MeasurableSet U) :
    (∫ z in Prod.fst ⁻¹' U, f z.2 ∂P) = ∫ x in U, ∫ z, f z ∂K x ∂A := by
  rw [← j,← m] at h
  have a : Integrable (fun z => f z.2) (A ⊗ₘ K) :=
    h.comp_measurable measurable_snd
  have b : (Prod.fst : X × X → X) ⁻¹' U = U ×ˢ univ := by ext; simp
  rw [← m,b,Measure.setIntegral_compProd v MeasurableSet.univ a.integrableOn]
  simp

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
