/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPulse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetSupport
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseEM

/-! # Local energy balance for the electron and thermal helium pair -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

/-- Convert a reading in units of 10²⁰ keV into joules. -/
def scale : ℝ := 10^20 * Fusion.keV

theorem scale_pos : 0 < scale := by norm_num [scale,Fusion.keV]

open Cuts.PhaseMoment in
theorem measured_slot {W : Set Space} {σ : SI.System W} {u : ℝ → Space → Cell}
    {b : Calibrated} {P : Parameters} (d : Spatial.Thermal σ b P u)
    (i : Fin 4) (t : ℝ) (z : Space) :
    (σ.u i).moment (SI.kinetic i) t z =
      10^20 * Fusion.keV * ∫ p, Operation.restore u t z (i.castSucc.castSucc,p) *
        shellK (masses i.castSucc.castSucc) p := by
  rw [Capped.moment,PhaseMoment.mean,PhaseMoment.cap,← integral_indicator measurableSet_ball,
    ← integral_const_mul]
  have e : SI.rest i = masses i.castSucc.castSucc := by fin_cases i <;> rfl
  apply integral_congr_ae
  filter_upwards [d.density i t z] with p h
  have q : SI.kinetic i p = Fusion.keV * shellK (masses i.castSucc.castSucc) p := by
    rw [SI.kinetic,e]
    rfl
  change _ = 10^20 * Fusion.keV * (u t (SI.light⁻¹ • z) _ * _)
  by_cases a : p ∈ ball (0:Space) (σ.u i).R
  · rw [indicator_of_mem a] at h ⊢
    rw [Cuts.part,q,← h]
    ring
  rw [indicator_of_notMem a] at h ⊢
  rw [mul_assoc,mul_left_comm Fusion.keV,← mul_assoc _ _ (shellK _ p)]
  linear_combination -Fusion.keV * shellK (masses i.castSucc.castSucc) p * h


theorem thermal_pair {b : Calibrated} {P : Parameters} {M L : ℝ} {u : Cell}
    (h : Packed P M L u) :
    Operation.kinetic b P u 2 + Operation.kinetic b P u 3 =
      Operation.deposit b u - Operation.radiation b u - Operation.extracted b P u := by
  have e := Operation.thermal_kinetic b h
  simp only [Fin.sum_univ_succ] at e
  change Operation.kinetic b P u 0 + (Operation.kinetic b P u 1 +
    (Operation.kinetic b P u 2 + (Operation.kinetic b P u 3 + 0))) = _ at e
  linarith only [e,Operation.fuel_kinetic b h]

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

def stock := (r.system.u 2).moment (SI.kinetic 2) + (r.system.u 3).moment (SI.kinetic 3)
def input := (r.system.born 2 + r.system.work 2) + (r.system.born 3 + r.system.work 3)
def flow := r.system.energyFlux 2 + r.system.energyFlux 3
def work := r.system.work 2 + r.system.work 3

theorem stock_eq (t : ℝ) (z : Space) : stock r t z = scale * carriers (r.phase t z) := by
  simp only [stock,Pi.add_apply,measured_slot r.certified.thermal,carriers,scale,mul_add]
  rfl

theorem input_eq (t : ℝ) (z : Space) :
    input r t z = scale * (Operation.deposit d.a.p (r.phase t z) -
      Operation.radiation d.a.p (r.phase t z) - Operation.extracted d.a.p P (r.phase t z)) +
      work r t z := by
  have a : Packed P (P.A+10*N) L (r.phase t z) := (Distributed.cells r).si.packed t z
  rw [← thermal_pair a]
  simp only [input,work,Pi.add_apply,Operation.born r.certified.thermal]
  change (scale * Operation.kinetic d.a.p P (r.phase t z) 2 + r.system.work 2 t z) +
    (scale * Operation.kinetic d.a.p P (r.phase t z) 3 + r.system.work 3 t z) = _
  ring

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
