/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointObserve

/-! # The two actual outgoing kinetic equations -/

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


/-- Fast and slowed alphas have the same mass and charge. The
measured slow-particle acceleration is exact for both classes. -/
theorem reads_fast
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) :
    Reads (Dilation.back (SI.light*Λ) ⁻¹' d.W) 4 (r.system.u 3).A
      (charges (Spatial.chargeUnit ε) 4) (r.run.run 0).u₀ (d.H ∘ Dilation.back Λ) r.run.J := by
  refine ⟨(r.system.u 3).acceleration,fun _ h => force_radius r.system 3 h,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have sm : QuasiMeasurePreserving (fun x : Space => SI.light • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume Spatial.light_pos.ne'
  filter_upwards [sm.ae (r.certified.fields t ⟨ht.1.le,ht.2⟩)] with z h hz v
  have e := h hz
  dsimp only at e
  rw [r.system.acceleration,e.1,e.2,Spatial.acceleration]
  have h₁ : Spatial.back (SI.light • z) = z := inv_smul_smul₀ Spatial.light_pos.ne' _
  rw [← CompleteRun.scale_back,h₁]
  rfl

/-- Both daughter equations originate in the same weak six-slot traces.
The neutron has no force, though its angular rate may still be nonzero. -/
theorem daughter_equations
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (pos : ∀ i, 0 ≤ α i) :
    ∃ u v : Cuts.Capped (Dilation.back (SI.light*Λ) ⁻¹' d.W),
      Daughter u d.a.p P r.cells 4 (r.system.u 3).A (α 4) ∧
      Daughter v d.a.p P r.cells 5 0 (α 5) := by
  have m : 0 ≤ P.A + 10*N := ((Distributed.cells r).packed 0 0).1
  obtain ⟨u,h⟩ := observe_daughter r.traces pos m (reads_fast r)
  obtain ⟨v,k⟩ := observe_daughter r.traces pos m (W := Dilation.back (SI.light*Λ) ⁻¹' d.W)
    (i:=5) reads_neutral
  exact ⟨u,v,h,k⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
