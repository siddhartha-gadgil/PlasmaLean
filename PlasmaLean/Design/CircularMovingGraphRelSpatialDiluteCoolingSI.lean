/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteCoolingLaw

/-! # Physical units and the uniform extra electron loss budget -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Cooling

variable {a : Preparation} {c N t : ℝ} {P : Parameters} {z : Zone a c N}
    {p : Inventory z} {b : Calibrated} {u : Cell} {ℓ : ℝ}


/-- One power density unit in W/m³. -/
def unit : ℝ := 10^20 * Fusion.keV

theorem units : unit = 16021.76634 := by
  norm_num [unit,Fusion.keV]

theorem unit_pos : 0 < unit := by rw [units]; norm_num

/-- A comparison for an additional sink L in W/m³ acting through the
cold replacement channel. The complementary controller is evaluated
on the augmented loss, before testing saturation. -/
structure Accepts (b : Calibrated) (P : Parameters) (u : Cell) (L : ℝ) : Prop where
  active : rawGate b u = 1
  pre : 127036.58530986 < unit * Operation.extracted b P u
  nonnegative : 0 ≤ L
  remaining : 16021.76634 < unit * controller b P u (L / unit)
  adjustment : unit * controller b P u (L / unit) = unit * Operation.extracted b P u - L
  total : unit * (rawRadiation u + L/unit + controller b P u (L/unit)) =
    unit * Operation.removed b P u
  source : law b P u (L / unit) = rawLaw b P u

theorem accepts_margin (p : Inventory z) (hc : P.c = c) (hq : P.q = 0.01)
    (h : t ∈ Icc (0:ℝ) 10) {L : ℝ} (q : 0 ≤ L)
    (bound : 1 < N * z.control.C t - L / unit) :
    Accepts a.p P (p.cell t) L := by
  obtain ⟨g,mv,v⟩ := reference p hc hq h
  have j : 1 ≤ excess a.p P (p.cell t) := by linarith
  have r : 1 < excess a.p P (p.cell t) - L/unit := by rwa [mv]
  have E := extracted j g
  have c₀ : controller a.p P (p.cell t) 0 = excess a.p P (p.cell t) := by
    rw [controller,sub_zero,smoothTransition.one_of_one_le j,mul_one]
  obtain ⟨u,e,m,l⟩ := respond v r
  refine ⟨g,?_,q,?_,?_,?_,l⟩
  · rw [E,units]
    linarith only [v]
  · simpa only [units,mul_one] using mul_lt_mul_of_pos_left u unit_pos
  · rw [e,c₀,E,mul_sub,mul_div_cancel₀ _ unit_pos.ne']
  · rw [Operation.removed,rawLoss,g,one_mul,← m]
    rfl

theorem accepts (p : Inventory z) (hc : P.c = c) (hq : P.q = 0.01)
    (h : t ∈ Icc (0:ℝ) 10) {L : ℝ} (q : L ∈ Icc 0 111014.81896986) :
    Accepts a.p P (p.cell t) L := by
  apply accepts_margin p hc hq h q.1
  have r : L / unit ≤ 6.929 := by
    rw [div_le_iff₀ unit_pos,units]
    linarith only [q.2]
  have v : 7.929 < N * z.control.C t := abundance (z:=z) h
  linarith only [v,r]

end Cooling

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
