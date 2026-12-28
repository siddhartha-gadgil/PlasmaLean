/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentSlack

/-! # One measure realizes all marginals and all vector tests -/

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

variable {m : Family} {j : Functional} {s t : Time}

theorem Priced.nonnegative (p : Priced K m j)
    (u : Inputs) (h : 0 ≤ record K u) : 0 ≤ target m j u := by
  rcases u with ⟨g,a⟩
  have k : ∀ γ : ↥(paths K), 0 ≤ Clock.read K g γ +
      ∑ i ∈ a.support, (i.scaleBy (a i)).value γ.val := by
    intro γ
    have e : 0 ≤ record K (g,a) (γ,fun i => orient (a i)) := h _
    rw [record,LinearMap.coprod_apply,Finsupp.lsum_apply,Finsupp.sum,add_apply,sum_apply] at e
    simp only [LinearMap.toSpanSingleton_apply,smul_apply,Leg.scalar_value] at e
    exact e
  have e := p.dual g a.support (fun i => i.scaleBy (a i)) k
  rw [target,LinearMap.coprod_apply,Finsupp.lsum_apply,Finsupp.sum]
  simpa only [LinearMap.toSpanSingleton_apply,Leg.scalar_price] using e

theorem constant_record (K : Set (ℝ × Space)) (r : ℝ) :
    ∃ u, ∀ y, record K u y = r := by
  obtain ⟨g,e⟩ := Clock.one K r
  refine ⟨(g,0),fun y => ?_⟩
  simp only [record,LinearMap.coprod_apply,map_zero,add_zero]
  exact e _

/-- A path law with the desired readings. Its last coordinates are
auxiliary. Their only effect is to absorb the quadratic remainders
of finite displacements on each queried interval. -/
theorem Priced.measure (p : Priced K m j) :
    ∃ (_ : MeasurableSpace (Sample K)) (μ : Measure (Sample K)),
      BorelSpace (Sample K) ∧ IsFiniteMeasure μ ∧
      (∀ t (f : Test), (∫ y, f (evalTime K t y) ∂μ) = m t f) ∧
      ∀ i, (∫ y, trial K i y ∂μ) = i.price j := by
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths p.base.compact)
  let : MeasurableSpace (Sample K) := borel _
  let : BorelSpace (Sample K) := ⟨rfl⟩
  obtain ⟨μ,b,h⟩ := Clock.represent (record K) (target m j) p.nonnegative (constant_record K)
  refine ⟨borel _,μ,⟨rfl⟩,b,?_,?_⟩
  · intro t f
    have u := h (Finsupp.single t f,0)
    simp only [record,target,LinearMap.coprod_apply,map_zero,add_zero,LinearMap.comp_apply,
      Clock.read,Clock.expect,Finsupp.lsum_single] at u
    exact u
  intro i
  have u := h (0,Finsupp.single i 1)
  simp only [record,target,LinearMap.coprod_apply,map_zero,zero_add,Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply,one_smul] at u
  exact u

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
