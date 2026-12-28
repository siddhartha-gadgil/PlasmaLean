/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedSurvey

/-! # Marked observations after fixing the physical solution -/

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


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}

/-- One pointwise field, independent of the external electrical draw. -/
def Marked (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)
    (E₀ B₀ Z F : ℝ)
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) : Prop :=
  d.Protected r ∧ ∀ draw : ℝ≥0,
    ∃ o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol),
    d.Record p o draw E₀ B₀ Z F r

theorem marked (pl : 0 < Λ) (he : 0 < ε) (pos : ∀ i, 0 ≤ α i)
    (sep : WallSeparated d.v d.W Λ) (clear : d.pair.Clear (SI.light*Λ))
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    (acc : p.Accurate d.sharp)
    {z : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}
    (u : z.Undisturbed) (bd : z.FieldBound E₀ B₀ ∧ z.PressureBound Z) (force : z.WeakForce F) :
    d.Marked p E₀ B₀ Z F z := by
  have prot := d.protection he pl u clear
  refine ⟨prot,?_⟩
  intro draw
  have q := PulsePlan.Accurate.quantified (ha:=d.sharp) (p:=p) acc
    (p.serves_amplitude tol (v:=d.v) (H:=d.H) (ε:=ε) (P:=P) (P₀:=P₀) (R:=R) (N:=N)
      (Q:=Q) (L:=L) (s:=s) (rate:=fun i z => α i/z^3))
  obtain ⟨o,m⟩ := q (WallNetwork.uniform draw) (WallNetwork.safe draw)
  obtain ⟨sol,ch,el,b,k,read⟩ := m z
  exact ⟨o,prot,sol,ch,el,b,k,b.passed.performance,
    b.budgets sol ch,b.passive read d.wall pl sep,d.heat pl sep pos,
    z.energy_balance d.field_continuous pos,bd.1,bd.2,force⟩

end Device


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
