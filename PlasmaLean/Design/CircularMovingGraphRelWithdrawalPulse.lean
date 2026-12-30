/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalMargin

/-! # Quantitative heat withdrawal on every time prefix and on the full physical vessel -/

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

def total (f : Cell → ℝ) (t : ℝ) :=
  cumulative r.cells f (vessel d (SI.light*Λ)) t

/-- Initial count, events and thermal energies are integrated over the
physical vessel and expressed in 10²⁰ particles or 10²⁰ keV.
The conversion reading includes the thermal helium share. -/
structure Full : Prop where
  positive : 0 < initial r
  crossing : Control.Crosses (signal r (vessel d (SI.light*Λ)))
  lower : ∀ t ∈ Ioc (0:ℝ) 10, Lower (initial r) t
    (total r (Operation.extracted d.a.p P) t)
    (total r (Operation.events d.a.p P) t)
    (total r (Operation.deposit d.a.p) t)
    (total r (Operation.radiation d.a.p) t)
  margin : ∀ t ∈ Ioc (0:ℝ) 10, 0.034*initial r*t <
    total r (Operation.extracted d.a.p P) t + total r (Operation.radiation d.a.p) t -
      total r (Operation.deposit d.a.p) t

theorem full (e : Comparison r) : Full r := by
  have p := mul_pos light_pos e.positive
  have j (t : ℝ) (h : t ∈ Ioc 0 10) :=
    robust x y (core_pos d p) (shell_nonneg d p) h e.launch
      (Tracks.prefix e.exhaust (Ioc_subset_Icc_self h))
      (Tracks.prefix e.events (Ioc_subset_Icc_self h))
      (Tracks.prefix e.conversion (Ioc_subset_Icc_self h))
      (Tracks.prefix e.radiation (Ioc_subset_Icc_self h))
  exact ⟨(j 1 (by norm_num)).1,full_crossing r e,
    fun t h => (j t h).2.1,fun t h => (j t h).2.2⟩

/-- The minimum dilation is independent of the chosen pulse history,
the time of observation and the positive duration of the prefix. -/
theorem full_pulse (hc : P.c = c) (hq : P.q = 0.01) :
    ∀ᶠ Λ in atTop, ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol, Full r := by
  filter_upwards [comparison (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C) hc hq]
    with Λ h r
  exact full r (h r)

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
