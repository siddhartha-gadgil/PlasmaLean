/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockSmooth
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockChain

/-! # Active inventories and reservoirs of births and removals -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


def box (D : Set Space) := I ×ˢ closure D

theorem box_compact (d : Regular D) : IsCompact (box D) :=
  isCompact_Icc.prod d.bd.isCompact_closure

def stock (D : Set Space) (ρ : ℝ → Space → ℝ) (t : ℝ) :=
  (volume.restrict D).withDensity (fun z => ENNReal.ofReal (ρ t z))

def live (D : Set Space) (ρ : ℝ → Space → ℝ) (t : ℝ) :=
  (stock D ρ t).map (fun x => (t,x))

def slab (D : Set Space) (a b : ℝ) :=
  (volume.restrict (Ioc a b)).prod (volume.restrict D)

/-- Positive part of a signed rate integrated in space and time.
Applied to the negative of that rate, it counts removals. -/
def packet (D : Set Space) (S : ℝ → Space → ℝ) (a b : ℝ) :=
  (slab D a b).withDensity (fun z => ENNReal.ofReal (S z.1 z.2))

/-- The first coordinate labels the active clock. At time t, the
reservoir of removals before t is frozen at the time of removal.
Later births are still waiting at the time and place of birth. -/
def total (D : Set Space) (ρ S : ℝ → Space → ℝ) (t : Time) :=
  live D ρ t.val + packet D (-S) 0 t.val + packet D S t.val 10

theorem Held.add {μ ν : Measure (ℝ × Space)} (m : Held K μ) (n : Held K ν) :
    Held K (μ+ν) := by
  let := m.finite
  let := n.finite
  exact ⟨inferInstance,ae_add_measure_iff.mpr ⟨m.support,n.support⟩⟩

theorem live_held (d : Regular D) (ht : t ∈ I)
    (m : Measurable (ρ t)) (h : ∀ᵐ x ∂volume.restrict D, ‖ρ t x‖ ≤ M) :
    Held (box D) (live D ρ t) := by
  have i := IntegrableOn.of_bound (μ:=volume) d.bd.measure_lt_top m.aestronglyMeasurable M h
  let : IsFiniteMeasure (stock D ρ t) := isFiniteMeasure_withDensity_ofReal i.2
  refine ⟨by unfold live; infer_instance,?_⟩
  have e : Measurable (fun x : Space => (t,x)) := measurable_const.prodMk measurable_id
  apply (ae_map_iff (p:=fun z => z ∈ box D) (μ:=stock D ρ t)
    e.aemeasurable (box_compact d).measurableSet).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem d.op.measurableSet] with x hx
  exact ⟨ht,subset_closure hx⟩

theorem live_integral
    (m : Measurable (ρ t)) (h : ∀ᵐ x ∂volume.restrict D, 0 ≤ ρ t x)
    {f : ℝ × Space → ℝ} (c : Continuous f) :
    ∫ z, f z ∂live D ρ t = value D f ρ t := by
  have e : Measurable (fun x : Space => (t,x)) := measurable_const.prodMk measurable_id
  rw [live,integral_map e.aemeasurable c.aestronglyMeasurable,stock,
    integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
