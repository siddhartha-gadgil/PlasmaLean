/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNormalize

/-! # Brownian histories for neutrons with physical time and position -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

end Gross.Tree

namespace Device
open Gross.Tree Gross.Splice Gross.Windows Gross.Join Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}


open Kinetic Kinetic.Joint

open Kinetic Kinetic.Joint


/-- The observer momentum q is the neutron momentum times
m_alpha/m_neutron. In these coordinates the measured velocity is
unchanged and the angular diffusion uses the same physical rate.
The entire law comes from the original slot-5 phase equation. -/
theorem Record.neutron_sde (rec : d.Record p o draw E₀ B₀ Z F r)
    (pos : ∀ i, 0 ≤ α i) :
    ∃ u : Cuts.Capped (Dilation.back (SI.light*Λ) ⁻¹' d.W),
      Daughter u d.a.p P r.cells 5 0 (α 5) ∧
      ∃ z : SI.System (Dilation.back (SI.light*Λ) ⁻¹' d.W),
        NeutronObserver z u (α 5) ∧ ∃ X B, WeakSDE p.E z 3 X B := by
  obtain ⟨_,u,_,h⟩ := daughter_equations r pos
  obtain ⟨z,j,c⟩ := neutron_observer h (pos 5)
  have k := rec.slot_enclosed (u:=z) (i:=3) c
  refine ⟨u,h,z,j,slot_sde k (neutronRate_nonneg (pos 5)) ?_⟩
  intro v
  rw [j.rate]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
