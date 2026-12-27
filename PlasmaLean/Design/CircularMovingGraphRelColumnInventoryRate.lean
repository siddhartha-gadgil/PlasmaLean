/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventoryCell
public import PlasmaLean.Design.CircularMovingGraphRelGateRaw

/-! # Rates of the scaled radial distributions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

variable {a : Preparation} {c N t : ℝ} {z : Zone a c N}

open Kernel.Local.Reaction Pulse.Exterior

namespace Inventory

variable (p : Inventory z)

/-- The physical pair test is quadratic in the number densities.
One factor of density is already built into the radial reaction rate. -/
theorem rawScore (ht : t ∈ Icc 0 10) {P : Parameters} (hc : P.c = c) (hq : P.q = 0.01)
    (W : Space × Space → ℝ) :
    Transfer.rawScore P W (p.cell t) = N * cellTest z t W := by
  have := (z.fuel_rotation ht).1.finite
  have := (z.fuel_rotation ht).2.finite
  let D : PacketPath 10 z.deuterons := p 0
  let T : PacketPath 10 z.tritons := p 1
  have h := count_eq_laws (D.population ht) (T.population ht)
    (fun y => scaledRate c (0.01*N) y * W y)
  rw [D.law ht,T.law ht] at h
  rw [Transfer.rawScore,hc,hq,cellTest,Kernel.Local.reaction,h,count,count,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (p.slot t 0),
    Measure.quasiMeasurePreserving_snd.ae (p.slot t 1)] with y d j
  simp only [pairDensity,Pi.mul_apply,d,j,scaledRate,D,T]
  ring

end Inventory

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
