/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphModalStep
public import PlasmaLean.Design.CircularMovingGraphGrazing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # An absorbing electric step for several species in one vessel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

abbrev PhasePoint := Space × Space

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The phase trajectories extend past the wall. Absorption is imposed only
when evaluating the terminal charge and kinetic energy. -/
structure ModalFlow (B : Space → Space) (ψ : Space → V) (m q : ℝ) where
  run : V → ℝ → PhasePoint → PhasePoint
  start : ∀ z y, run z 0 y = y
  path : ∀ z y h, Driven B ψ z m q (fun t => (run z t y).1) (fun t => (run z t y).2) h
  joint : Continuous (fun w : V × ℝ × PhasePoint => run w.1 w.2.1 w.2.2)
  smooth : ∀ z, Differentiable ℝ (fun w : ℝ × PhasePoint => run z w.1 w.2)
  inverse : ∀ z t y, run z (-t) (run z t y) = y

variable {B : Space → Space} {ψ : Space → V} {m q : ℝ} {U : Set Space} {h R : ℝ}

/-- Different species may have overlapping phase distributions. The marginal
on position and velocity suffices for the null-set argument. -/
theorem ModalFlow.regular (F : ModalFlow B ψ m q) (z : V) (h : ℝ)
    (op : IsOpen U) (w : GrazingWall U)
    {μ : Measure PhasePoint} (ac : μ ≪ (volume : Measure Space).prod volume)
    (init : ∀ᵐ y ∂μ, y.1 ∈ U) :
    ∀ᵐ y ∂μ, RegularPath U h (fun t => (F.run z t y).1) := by
  let back := fun y : ℝ × PhasePoint => F.run z (-y.1) y.2
  have db : Differentiable ℝ back :=
    (F.smooth z).comp (differentiable_fst.neg.prodMk differentiable_snd)
  refine regular_ae (v := fun y t => (F.run z t y).2) op w ?_ ac ?_ ?_
    back db.differentiableOn (fun y t _ => F.inverse z t y)
  · simp [PhasePoint,Space,Module.finrank_prod]
  · simpa only [F.start] using init
  · exact fun y t ht => (F.path z y h).position t (Ioo_subset_Icc_self ht)

variable {ι : Type} [Countable ι] [MeasurableSpace ι] [TopologicalSpace ι]
  [DiscreteTopology ι] [BorelSpace ι] {M Q : ι → ℝ}
  {μ : Measure (ι × PhasePoint)}

/-- A self-consistent voltage with exact energy accounting for an arbitrary
countable mixture of species. No non-grazing or killed-moment measurability
hypothesis on the family of trajectories is required. -/
theorem flight_step (F : ∀ i, ModalFlow B ψ (M i) (Q i)) (op : IsOpen U) (w : GrazingWall U)
    (ph : 0 ≤ h) (s : Differentiable ℝ ψ) (van : ∀ y ∈ frontier U, ψ y = 0)
    (bd : ∀ y ∈ U, ‖ψ y‖ ≤ R) (ac : μ.map Prod.snd ≪ (volume : Measure Space).prod volume)
    (init : ∀ᵐ x ∂μ, x.2.1 ∈ U)
    (iq : Integrable (fun x => Q x.1) μ)
    (ik : Integrable (fun x => kinetic (M x.1) x.2.2) μ) :
    let p := fun (x : ι × PhasePoint) z t => ((F x.1).run z t x.2).1
    let a := ∫ x, Q x.1 • ψ x.2.1 ∂μ
    let b := fun z => ∫ x, Q x.1 • killedMoment U h ψ (p x) z ∂μ
    let K := fun z (x : ι × PhasePoint) => kinetic (M x.1)
      ((F x.1).run z (terminalTime U h (p x z)) x.2).2
    ∃ z : V, z = center a (b z) ∧ Integrable (K z) μ ∧
      (∫ x, K z x ∂μ) + fieldEnergy (b z) =
        (∫ x, kinetic (M x.1) x.2.2 ∂μ) + fieldEnergy a := by
  intro p a b K
  have c : Continuous (fun w : ι × V × ℝ × PhasePoint => (F w.1).run w.2.1 w.2.2.1 w.2.2.2) :=
    continuous_prod_of_discrete_left.mpr fun i => (F i).joint
  have cx (x : ι × PhasePoint) : Continuous (Function.uncurry (p x)) :=
    ((F x.1).joint.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))).fst
  have cs : Continuous (fun x : ι × PhasePoint => ψ x.2.1) :=
    s.continuous.comp continuous_snd.fst
  refine modal_step (v := fun x z t => ((F x.1).run z t x.2).2) (p := p)
    (m := fun x => M x.1) (v₀ := fun x => x.2.2) (x₀ := fun x => x.2.1)
    (B := B) op ph s van bd iq ik cs.aestronglyMeasurable init
    (.of_forall fun x => (cx x).continuousOn) ?_ ?_ ?_
  · intro z
    have ct : Continuous (fun y : (ι × PhasePoint) × ℝ => p y.1 z y.2) :=
      (c.comp (continuous_fst.fst.prodMk (continuous_const.prodMk
        (continuous_snd.prodMk continuous_fst.snd)))).fst
    exact (killed_measurable op ph ct.continuousOn s.continuous).aestronglyMeasurable
  · intro z
    have hi : ∀ᵐ y ∂μ.map Prod.snd, y.1 ∈ U :=
      (ae_map_iff measurable_snd.aemeasurable (measurable_fst op.measurableSet)).mpr init
    have reg (i : ι) := ae_of_ae_map measurable_snd.aemeasurable
      ((F i).regular z h op w ac hi)
    filter_upwards [ae_all_iff.mpr reg] with x hx
    exact hx x.1
  · intro z
    refine .of_forall fun x => ⟨(F x.1).path z x.2 h,?_,?_,?_⟩
    · exact (cx x).comp (continuous_const.prodMk continuous_id)
    · exact congrArg Prod.fst ((F x.1).start z x.2)
    · exact congrArg Prod.snd ((F x.1).start z x.2)
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
