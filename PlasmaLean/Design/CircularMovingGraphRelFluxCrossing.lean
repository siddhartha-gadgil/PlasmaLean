/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxStrips
public import PlasmaLean.Design.CircularMovingGraphRelFluxVariation
public import PlasmaLean.Design.CircularMovingGraphRelFluxCombined

/-! # Transport across the boundary measured on the two moving strips -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

open Aperture

/-- For positive h the first strip samples fluence outside the cut
with a predecessor inside. The second samples fluence inside with
a predecessor outside. The two terms use the identical physical
direction. -/
def crossing (D : Set Space) (b u t h : ℝ) (n : Direction) :=
  (∫ z in shift D (h • velocity n) \ D, m.fluence b u t z (velocity n)) -
  (∫ z in D \ shift D (h • velocity n), m.fluence b u t z (velocity n))

variable {D : Set Space}

theorem crossing_eq (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (b u t h : ℝ) (n : Direction) :
    m.crossing D b u t h n = (∫ z in D, m.shifted b u t h (z,n)) -
      (∫ z in D, m.shifted b u t 0 (z,n)) := by
  have c : Continuous (fun z => m.fluence b u t z (velocity n)) :=
    m.continuous_fluence _ _ _ continuous_id continuous_const
  simpa only [crossing,shifted,zero_smul,add_zero] using strips md bd c (h • velocity n)

theorem crossing_integral (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (b u t h : ℝ) :
    Integrable (m.crossing D b u t h) isotropic ∧
    (∫ n, m.crossing D b u t h n ∂isotropic) =
    (∫ y, m.shifted b u t h y ∂law D) - (∫ y, m.shifted b u t 0 y ∂law D) := by
  have i (l : ℝ) : Integrable (fun n => ∫ z in D, m.shifted b u t l (z,n)) isotropic :=
    (Aperture.integrable bd (m.continuous_shifted b u t l)).integral_prod_right
  have e := funext (m.crossing_eq md bd b u t h)
  rw [e,Aperture.reverse bd (m.continuous_shifted b u t h),
    Aperture.reverse bd (m.continuous_shifted b u t 0)]
  exact ⟨(i h).sub (i 0),integral_sub (i h) (i 0)⟩

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
