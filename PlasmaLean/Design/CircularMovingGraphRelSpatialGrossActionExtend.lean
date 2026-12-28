/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSlack

/-! # A positive extension realizing the action constraints -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {m : Family} {j : Bill} {s t : Time}

theorem Prices.nonnegative (p : Prices K m j)
    (u : Instrument) (h : 0 ≤ instrument K u) : 0 ≤ charges m j u := by
  rcases u with ⟨g,a⟩
  have k : ∀ γ : ↥(paths K), 0 ≤ Clock.read K g γ +
      ∑ i ∈ a.support, (i.scaleBy (a i)).value γ.val := by
    intro γ
    have e : 0 ≤ instrument K (g,a) (γ,fun i => Current.orient (a i)) := h _
    rw [instrument,LinearMap.coprod_apply,Finsupp.lsum_apply,Finsupp.sum,add_apply,sum_apply] at e
    simp only [LinearMap.toSpanSingleton_apply,smul_apply,Ticket.scalar_value] at e
    exact e
  have e := p.dual g a.support (fun i => i.scaleBy (a i)) k
  rw [charges,LinearMap.coprod_apply,Finsupp.lsum_apply,Finsupp.sum]
  simp only [LinearMap.toSpanSingleton_apply]
  exact e.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => i.scalar_price j (a i)))

theorem constant_instrument (K : Set (ℝ × Space)) (r : ℝ) :
    ∃ u, ∀ y, instrument K u y = r := by
  obtain ⟨g,e⟩ := Clock.one K r
  refine ⟨(g,0),fun y => ?_⟩
  simp only [instrument,LinearMap.coprod_apply,map_zero,add_zero]
  exact e _

/-- A path law with the desired readings. Its last coordinates are
auxiliary. They absorb the quadratic errors and the slack in the
one-sided action budget on each interval. -/
theorem Prices.measure (p : Prices K m j) :
    ∃ (_ : MeasurableSpace (Outcome K)) (μ : Measure (Outcome K)),
      BorelSpace (Outcome K) ∧ IsFiniteMeasure μ ∧
      (∀ t (f : Test), (∫ y, f (atClock K t y) ∂μ) = m t f) ∧
      ∀ i, (∫ y, quoteTest K i y ∂μ) = i.price j := by
  let : CompactSpace ↥(paths K) := isCompact_iff_compactSpace.mp (compact_paths p.base.compact)
  let : MeasurableSpace (Outcome K) := borel _
  let : BorelSpace (Outcome K) := ⟨rfl⟩
  obtain ⟨μ,b,h⟩ := Clock.represent (instrument K) (charges m j) p.nonnegative (constant_instrument K)
  refine ⟨borel _,μ,⟨rfl⟩,b,?_,?_⟩
  · intro t f
    have u := h (Finsupp.single t f,0)
    simp only [instrument,charges,LinearMap.coprod_apply,map_zero,add_zero,LinearMap.comp_apply,
      Clock.read,Clock.expect,Finsupp.lsum_single] at u
    exact u
  intro i
  have u := h (0,Finsupp.single i 1)
  simp only [instrument,charges,LinearMap.coprod_apply,map_zero,zero_add,Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply,one_smul] at u
  exact u

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
