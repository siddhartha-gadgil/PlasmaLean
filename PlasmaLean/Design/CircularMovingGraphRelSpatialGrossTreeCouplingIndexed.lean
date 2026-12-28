/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingFibre

/-! # Actual device kernels for the integrated relativistic generator -/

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


/-- For an arbitrary pulse subinterval, disintegrate the actual signed-source
balance at the complete incoming time, position, and momentum. The conditional
terminal and occupation laws are light-cone supported and obey the generator
identity for each smooth tensor at almost every input. This statement does
not assert consistency between different subintervals. -/
theorem Record.kinetic_kernels (rec : d.Record p o draw E₀ B₀ Z F r)
    (i : Fin 4) (b : 0 ≤ α i.castSucc.castSucc) {a t : ℝ}
    (j : a ∈ I) (k : t ∈ I) (l : a ≤ t) :
    ∃ K L, Kinetic.Conditional p.E r.system i a t K L := by
  obtain ⟨_,h⟩ := (rec.enclosed i).2 1
  obtain ⟨_,v⟩ := rec.kinetic_balance i
  exact Kinetic.conditional h.reg v (fun z => coefficient_nonneg i z b) j k l

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
