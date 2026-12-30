/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalNegligible

/-! # Controller extraction, field work and measured electron plus ash energy on the same pulse -/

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

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

structure Energy : Prop extends Full r where
  exact_work : ∀ t ∈ Retain.I,
    scale * carrierChange r (vessel d (SI.light*Λ)) t =
      scale * (total r (Operation.extracted d.a.p P) t + total r (Operation.radiation d.a.p) t -
        total r (Operation.deposit d.a.p) t) - electricalWork r t
  drop : ∀ t ∈ Ioc (0:ℝ) 10, 0.0339*initial r*t < carrierChange r (vessel d (SI.light*Λ)) t

theorem energy (e : Comparison r) (sep : WallSeparated d.v d.W Λ)
    (small : ∀ t ∈ Retain.I, |electricalWork r t| ≤
      scale*0.000001 * (coreMass d (SI.light*Λ) + shellMass d (SI.light*Λ)) * t) :
    Energy r := by
  have p := full r e
  have w {v : ℝ} (i : v ∈ Retain.I) := work_balance r e.positive sep i
  refine ⟨p,fun _ i => w i,?_⟩
  intro t ht
  have h := Ioc_subset_Icc_self ht
  have a := (abs_le.mp e.launch).1
  unfold allowance at a
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a ht.1.le) scale_pos.le
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith only [w h,(abs_le.mp (small t h)).2,b,mul_lt_mul_of_pos_left (p.margin t ht) scale_pos,
    mul_pos scale_pos (mul_pos p.positive ht.1)]

/-- All measurements are taken from the actual metered run. No bound
on the electric field is imposed on the input data of this theorem. -/
theorem energy_pulse (hc : P.c = c) (hq : P.q = 0.01)
    (hL : Q < L) (m : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) :
    ∀ᶠ Λ in atTop, ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol, Energy r := by
  have k := small_work d P N ε hL m sg
    (mul_pos scale_pos (show (0:ℝ) < 0.000001 by norm_num))
  filter_upwards [comparison (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C) hc hq,
    d.wall.separated,k] with Λ h sep u r
  exact energy r (h r) sep (u r)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
