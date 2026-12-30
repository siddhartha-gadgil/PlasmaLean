/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalGrid

/-! # From finite grids to arbitrary observation times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

section Finite
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι m} {G : Ω → ℝ}
    {X M : ι → Ω → ℝ}

theorem countable {B : ι → Set Ω} (f : Integrable G μ) (n : 0 ≤ᵐ[μ] G)
    (a : ∀ t, MeasurableSet[ℱ t] (B t))
    (h : ∀ t S, MeasurableSet[ℱ t] S → S ⊆ B t →
      μ.real S * c ≤ ∫ x in S, G x ∂μ)
    (e : ℕ → ι) :
    μ.real (⋃ j, B (e j)) * c ≤ ∫ x, G x ∂μ := by
  let s := fun j => (Finset.range j).image e
  let U := fun j => ⋃ t ∈ s j, B t
  have k : Monotone s := fun _ _ l => Finset.image_mono e (Finset.range_mono l)
  have q : Monotone U := fun _ _ i => biUnion_subset_biUnion_left (k i)
  have r : (⋃ j, U j) = ⋃ j, B (e j) := by
    ext x
    simp only [U,s,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨n,i,h,k⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨l,k⟩
    rintro ⟨l,h⟩
    exact ⟨l+1,e l,Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self l)),h⟩
  have w := tendsto_measure_iUnion_atTop (μ:=μ) q
  rw [r] at w
  refine le_of_tendsto' (((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp w).mul_const c) ?_
  exact fun j => (grid f a h (s j)).trans (setIntegral_le_integral f n)

variable [TopologicalSpace ι] [TopologicalSpace.SeparableSpace ι] [Nonempty ι]

theorem dense (f : Integrable G μ) (n : 0 ≤ᵐ[μ] G)
    (v : ∀ᵐ z ∂μ, Continuous (fun t => X t z))
    (a : ∀ t, MeasurableSet[ℱ t] {z | c < X t z})
    (h : ∀ t S, MeasurableSet[ℱ t] S → S ⊆ {z | c < X t z} →
      μ.real S * c ≤ ∫ x in S, G x ∂μ)
    (p : 0 ≤ c) (u : c < r) :
    μ.real {z | ∃ t, r ≤ X t z} * c ≤ ∫ x, G x ∂μ := by
  obtain ⟨e,d⟩ := TopologicalSpace.exists_dense_seq ι
  refine le_trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono
    (measure_ne_top μ _) (measure_mono_ae ?_)) p) (countable f n a h e)
  filter_upwards [v] with z i l
  obtain ⟨t,m⟩ := l
  obtain ⟨j,w⟩ := d.exists_mem_open (isOpen_lt continuous_const i) ⟨t,u.trans_le m⟩
  exact mem_iUnion.mpr ⟨j,w⟩

end Finite

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
