/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorMeasured

/-! # Burn and gain bounds on the actual event and electron counts -/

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


/-- The same initial electron count normalizes every quantity. The gain uses
the conservative release of 17589 keV per birth and 50 keV per initial electron.
The constant B is independent of the device size, time and branch. -/
structure BurnWindow (B : ℝ) : Prop where
  positive : 0 < initial r
  source : ∀ t ∈ Retain.I,
    |reading r (Operation.events d.a.p P) t / initial r -
      (coreWeight d*x.control.r.rate t + (1-coreWeight d)*y.control.r.rate t)| ≤
      B/(SI.light*Λ)
  counts : Tracks (coreWeight d) (1-coreWeight d) (B/(SI.light*Λ))
    (fun t => total r (Operation.events d.a.p P) t / initial r)
    x.s.burn y.s.burn
  fraction : 2*total r (Operation.events d.a.p P) 10 / initial r ∈
    Ioo (0.1035*coreWeight d+0.0932*(1-coreWeight d))
      (0.1154*coreWeight d+0.1050*(1-coreWeight d))
  gain : 17589*total r (Operation.events d.a.p P) 10 / (50*initial r) ∈ Ioo 16.39 20.30

theorem measured_window (hc : P.c = c) (hq : P.q = 0.01) :
    ∃ B ≥ 0, ∀ᶠ Λ in atTop,
      ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
        BurnWindow r B := by
  obtain ⟨B,p,h⟩ := source_accuracy (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C) hc hq
  refine ⟨B,p,?_⟩
  filter_upwards [h,full_pulse (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C) hc hq]
    with Λ e g r
  have j := count_tracks r e.1 (e.2.2 r)
  have k := j.prefix (show (10:ℝ) ∈ Retain.I by norm_num [Retain.I])
  have i := weighted_window (coreWeight_range d) (Zone.core_burn x) (Zone.shell_burn y)
    (k.trans (by linarith only [e.2.1]))
  rw [← mul_div_assoc] at i
  exact ⟨(g r).positive,e.2.2 r,j,i,gain_window (coreWeight_range d) i⟩

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
