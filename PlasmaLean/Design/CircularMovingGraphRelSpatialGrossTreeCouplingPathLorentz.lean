/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathMomentum

/-! # Collisionless Lorentz characteristics on the measured pulse -/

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


/-- Vanishing scattering amplitude restores absolutely continuous
Lorentz momentum on each complete lifetime, on the same histories
as the continuous SI process and signed work identity. -/
theorem Record.kinetic_lorentz (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) (b : α i.castSucc.castSucc = 0) :
    ∃ X, Kinetic.Dynamics p.E r.system i X ∧ ∀ᵐ z ∂X,
      Kinetic.Primitive (Kinetic.particleMomentum z) (Kinetic.particleForce r.system i z)
        (z Kinetic.first).1 (z Kinetic.last).1 := by
  obtain ⟨_,_,h⟩ := rec.kinetic_ledger i b.ge
  obtain ⟨_,u⟩ := rec.kinetic_balance i
  refine ⟨_,h.dynamics u,h.collisionless ?_⟩
  intro v
  simp only [r.certified.rate_eq,b,zero_div]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
