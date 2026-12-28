/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentSlab

/-! # Exact equality of the represented and measured spacetime currents -/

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

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


def histories (μ : Measure Y) (X : Y → ℝ → Space) :=
  spacetime μ (location X) (pathSpeed X)

def observed (D : Set Space) (J : ℝ → Space → Space) :=
  (slab (volume.restrict D) 10).withDensityᵥ (Function.uncurry J)

/-- The same ensemble represents the vector measure, even on arbitrary
Borel spacetime sets. This determines current in Borel moving
regions. It makes no assertion about boundary traces. -/
theorem Evolution.borel (e : Evolution D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (r : Matches D J μ X) :
    histories μ X = observed D J := by
  let := h.finite
  have w : observed D J = spacetime (volume.restrict D) Prod.snd (Function.uncurry J) := by
    apply VectorMeasure.ext
    intro C c
    rw [spacetime_apply measurable_snd (e.current_int (t:=10) Clock.finish.property) c,
      observed,withDensityᵥ_apply (e.current_int (t:=10) Clock.finish.property) c]
    rfl
  rw [w,histories]
  apply spacetime_eq h.joint (velocity_int h Clock.finish.property) measurable_snd
    (e.current_int (t:=10) Clock.finish.property)
  intro t ht U a
  apply closed_agree a h.joint (velocity h) (velocity_int h ht) measurable_snd
    e.law.current (e.current_int ht)
  intro f
  have k := r f 0 Clock.launch.property t ht ht.1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1] at k
  exact (integral_prod _ (joint_integrable h f.v 0 t)).trans <|
    k.trans (integral_prod _ (e.probe_int ht f.v)).symm

theorem Evolution.borel_apply (e : Evolution D W A M ρ S J)
    (h : SpatialLaw D ρ S μ B E X) (r : Matches D J μ X)
    {C : Set (ℝ × Space)} (c : MeasurableSet C) :
    (∫ p in {p : ℝ × Y | (p.1,X p.2 p.1) ∈ C}, deriv (X p.2) p.1 ∂slab μ 10)
      = ∫ p in C, J p.1 p.2 ∂slab (volume.restrict D) 10 := by
  have l := congrArg (fun v : VectorMeasure (ℝ × Space) Space => v C) (e.borel h r)
  dsimp only [histories,observed] at l
  rw [spacetime_apply (u:=location X) h.joint (velocity_int h Clock.finish.property) c,
    withDensityᵥ_apply (e.current_int (t:=10) Clock.finish.property) c] at l
  exact l

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
