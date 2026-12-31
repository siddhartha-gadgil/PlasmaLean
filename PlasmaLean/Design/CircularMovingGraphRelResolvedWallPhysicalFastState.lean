/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompact

/-! # A physical L¹ representative of every positive-time relaxed state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

theorem Chamber.support (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioc (0:ℝ) 10) :
    ∀ᵐ z ∂Species.ν, z ∉ Angular.cylinder (Λ*b.R+s) L → Y s z = 0 := by
  refine support_closed (cylinder_compact _ _).measurableSet ?_
  intro η e
  obtain ⟨_,w⟩ := h.controlled
  obtain ⟨α,⟨r⟩,a,j⟩ := (h.populated.and (w.and (h.controlled.meshed y p e))).exists
  obtain ⟨n,⟨_,k⟩,i⟩ := ((a r).and (j r)).exists
  have ps := Ioc_subset_Icc_self p
  exact ⟨_,i s (left_mem_Icc.mpr p.2),
    ((k s ps).and ((r.run n).full.location s ps).1).mono fun z v u => by
      by_cases c : z.1 ∈ closedBall (0:Space) (Λ*b.R+s)
      · exact v.1 (fun l => u ⟨c,mem_univ _,l⟩)
      exact v.2 c⟩

theorem Chamber.integrable (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioc (0:ℝ) 10) : Integrable (⇑(Y s)) Species.ν := by
  let U := Angular.cylinder (Λ*b.R+s) L
  have q := cylinder_compact (Λ*b.R+s) L
  have : IsFiniteMeasure (Species.ν.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact q.measure_lt_top⟩
  have j : IntegrableOn (⇑(Y s)) U Species.ν :=
    ((Lp.memLp (Y s)).restrict U).integrable (by norm_num)
  apply ((integrable_indicator_iff q.measurableSet).mpr j).congr
  filter_upwards [h.support y p] with z hz
  by_cases a : z ∈ U
  · exact indicator_of_mem a _
  rw [indicator_of_notMem a,hz a]

/-- The limiting state is in the physical L¹ space and retains its
momentum ceiling, so it may be inserted into the actual collision law. -/
theorem Chamber.total (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (p : s ∈ Ioc (0:ℝ) 10) :
    ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y s) ∧ Truncated L X := by
  let X := (h.integrable y p).toL1 _
  have a : ⇑X =ᵐ[Species.ν] ⇑(Y s) := (h.integrable y p).coeFn_toL1
  refine ⟨X,a,?_⟩
  filter_upwards [a,h.support y p] with z e u
  intro m
  exact e.trans (u (fun t => m t.2.2))

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
