/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentSpacetime

/-! # A determining family of spacetime cylinders -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} {u v : ℝ × Y → Space} {p q : ℝ × Z → Space}

theorem ext_spacetime {V W : VectorMeasure (ℝ × Space) Space}
    (h : ∀ t, ∀ A : Set Space, IsClosed A → V (Iic t ×ˢ A) = W (Iic t ×ˢ A))
    (one : V univ = W univ) : V = W := by
  have x : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
    refine ⟨fun n => Iic (n:ℝ),fun n => ⟨_,rfl⟩,eq_univ_iff_forall.mpr ?_⟩
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨n,hn⟩
  have y : IsCountablySpanning {A : Set Space | IsClosed A} :=
    ⟨fun _ => univ,fun _ => isClosed_univ,eq_univ_iff_forall.mpr fun z => mem_iUnion.mpr ⟨0,mem_univ z⟩⟩
  have g := generateFrom_eq_prod
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed)).symm x y
  apply VectorMeasure.ext_of_generateFrom _ _ g.symm
    (isPiSystem_Iic.prod isPiSystem_isClosed) one
  rintro _ ⟨_,⟨t,rfl⟩,A,a,rfl⟩
  exact h t A a

theorem spacetime_eq [SFinite μ] [SFinite ν]
    (m : Measurable u) (i : Integrable v (slab μ 10))
    (n : Measurable p) (j : Integrable q (slab ν 10))
    (eq : ∀ t ∈ I, ∀ A : Set Space, IsClosed A →
      (∫ y in u ⁻¹' A, v y ∂slab μ t) = ∫ z in p ⁻¹' A, q z ∂slab ν t) :
    spacetime μ u v = spacetime ν p q := by
  apply ext_spacetime
  · intro t A a
    rw [cylinder m i a,cylinder n j a]
    exact eq _ ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩ A a
  rw [spacetime_apply m i MeasurableSet.univ,spacetime_apply n j MeasurableSet.univ]
  simpa only [preimage_univ] using eq 10 Clock.finish.property univ isClosed_univ

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
