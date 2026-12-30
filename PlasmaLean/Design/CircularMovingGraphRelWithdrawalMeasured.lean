/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalCore

/-! # Energy change of electrons and thermal helium from actual momentum tests -/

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

/-- Kinetic energy in electrons and thermal helium, both read from
the spatial distribution. Fast helium is excluded until conversion. -/
def carriers (u : Cell) : ℝ :=
  (∫ p, u (2,p) * shellK (masses 2) p) + ∫ p, u (3,p) * shellK (masses 3) p

theorem carriers_at {a : Preparation} {c N : ℝ} (z : Zone a c N)
    {t : ℝ} (h : t ∈ Retain.I) :
    carriers ((inventory z).cell t) = N * (z.control.k t + 22.5*z.control.ash t) := by
  have ash : (∫ p, shellK Collision.A p ∂z.slow t) = 22.5 * z.control.ash t := by
    have pos : 0 ≤ z.control.ash t := sub_nonneg.mpr (z.s.counts h).2.1
    rw [Zone.slow,integral_smul_measure,ENNReal.toReal_ofReal pos,smul_eq_mul,mul_comm]
    exact congrArg (· * z.control.ash t) ((a.p.ash.mean_eq id).symm.trans a.p.slow)
  have el : (∫ p, shellK (restEnergy Bosch.electron) p ∂z.electronFlow t) =
      z.control.k t := by
    rw [z.electronFlow_eq h]
    exact ((z.control.profile h).mean_eq id).symm.trans (z.control.values h).2.1
  have e (i : Fin 6) :
      (∫ p, (inventory z).cell t (i,p) * shellK (masses i) p) =
      N * ∫ p, shellK (masses i) p ∂speciesLaw z i t :=
    (inventory z).test h _ _ (kinetic_meas _)
  rw [carriers,e 2,e 3,mul_add]
  exact congrArg₂ (· + ·) (congrArg (N * ·) el) (congrArg (N * ·) ash)

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}


def carrierChange (D : Set Space) (t : ℝ) :=
  (∫ z in D, carriers (Operation.restore r.cells 0 z)) -
    ∫ z in D, carriers (Operation.restore r.cells t z)

variable (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01)

include p sub


theorem change_reading (h : t ∈ Retain.I) :
    carrierChange r D t = volume.real D * x.control.carrierDrop t := by
  have i : (0:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have n : x.control.ash 0 = 0 := by simp [Control.ash,x.control.s.zb,x.control.s.zf]
  rw [carrierChange,read_cell r p sub i,read_cell r p sub h,carriers_at x i,carriers_at x h,
    n,mul_zero,add_zero,one_mul,one_mul,Control.carrierDrop,mul_sub]

include hc hq

theorem measured_balance (h : t ∈ Retain.I) :
    cumulative r.cells (Operation.extracted d.a.p P) D t +
      cumulative r.cells (Operation.radiation d.a.p) D t -
      cumulative r.cells (Operation.deposit d.a.p) D t = carrierChange r D t := by
  rw [change_reading r p sub h,← show signal r D t +
      cumulative r.cells (Operation.radiation d.a.p) D t = volume.real D * x.control.carrierDrop t
        from signal_balance r p sub hc hq h,signal]
  ring

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
