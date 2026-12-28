/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationPhase

/-! # Activated SI powers of a homogeneous radial cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Column Rel.Kernel

variable {a : Preparation} {c N t : ℝ} {P : Parameters} {z : Zone a c N}
    (p : Inventory z) (hc : P.c = c) (hq : P.q = 0.01) (h : t ∈ Icc (0:ℝ) 10)

include h

theorem reference_alpha :
    deposit a.p (p.cell t) = N * z.deposited.rate t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [deposit,j.gate h,j.deposit h,j.fast h]
  change 1 * (N * (3*z.s.energy t - 22.5*(3*z.s.fast t)) + 22.5*(3*(N*z.s.fast t))) =
    N * (3*z.s.energy t)
  ring

theorem reference_rad :
    radiation a.p (p.cell t) = N * z.control.B t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [radiation,j.gate h,j.radiation h,one_mul]

theorem reference_fast :
    rawCount (p.cell t) 4 = N * z.s.fast t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [j.number]
  have k := (z.emissions h).1
  change (z.helium t).real univ + (z.s.burn t-z.s.fast t) = _ at k
  change N * (z.helium t).real univ = _
  congr 1
  linarith

include hc hq

theorem reference_events :
    events a.p P (p.cell t) = N * (Kernel.rates z.fit a.ht z.d).rate t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [events,j.gate h,p.rawScore h hc hq,one_mul]
  exact congrArg (N * ·) (Kernel.Local.cell_count z h)

theorem reference_extracted :
    extracted a.p P (p.cell t) = N * z.control.C t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [extracted,removed,rawLoss,j.gate h,j.removed (p.rawScore h hc hq _) (p.rawScore h hc hq _) h,
    reference_rad p h]
  ring

theorem reference_loss :
    lossK a.p P (p.cell t) = N * z.eventTest (incidentK a.θ) t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [lossK,j.gate h,p.rawScore h hc hq,one_mul,Kernel.Local.cellTest,
    Kernel.Local.reaction_eq z h (fuel_observable P).meas]
  unfold Zone.eventTest Burn.spent
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  by_cases n : kernel c a.θ y = 0
  · simp [n]
  rw [Function.comp_apply,fuel_scaled (by linarith [a.ht.1]) n]

theorem reference_produced :
    produced a.p P (p.cell t) = N * (Kernel.rates z.fit a.ht z.d).power t := by
  have j : Measurements z (p.cell t) t := p.test h
  rw [produced,j.gate h,p.rawScore h hc hq,one_mul,Kernel.Local.cellTest,
    Kernel.Local.reaction_eq z h tests_continuous.2.1.measurable]
  change _ = N * z.eventTest (Kernel.H a.θ) t
  unfold Zone.eventTest Burn.spent
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  by_cases n : kernel c a.θ y = 0
  · simp [n]
  rw [Function.comp_apply,(born_scaled (by linarith [a.ht.1]) n).1]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
