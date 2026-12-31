/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastUncut

/-! # Untruncated limiting cells through the initial layer -/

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



/-- The radial phase curve has an L¹ representative with the same
momentum cap throughout the closed time interval, including launch. -/
theorem Chamber.full (h : Chamber d L hi) (y : Isotropic d L hi Y)
    {t : ℝ} (p : t ∈ Icc (0:ℝ) 10) :
    ∃ X : Total, ⇑X =ᵐ[Species.ν] ⇑(Y t) ∧ Truncated L X := by
  rcases p.1.eq_or_lt with e|e
  · subst t
    obtain ⟨_,g,_,_,_,_,_,l,_⟩ := b.compatible
    have j := d.profile.data
    obtain ⟨A,_,r⟩ := piece_ball j
    have b₀ : ∀ᵐ z ∂Species.ν, z ∉ Angular.cylinder A L → Y 0 z = 0 := by
      filter_upwards [y.initial] with z a o
      rw [a]
      by_contra t
      have n := r .scalar z.2.1 z.1 z.2.2 t
      exact o ⟨mem_closedBall_zero_iff.mpr n.1,mem_univ _,
        mem_closedBall_zero_iff.mpr (n.2.trans (g.trans (l.trans h.room.le)))⟩
    let U := Angular.cylinder A L
    have c := cylinder_compact A L
    have : IsFiniteMeasure (Species.ν.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact c.measure_lt_top⟩
    have i : IntegrableOn (⇑(Y 0)) U Species.ν :=
      ((Lp.memLp (Y 0)).restrict U).integrable (by norm_num)
    have k : Integrable (⇑(Y 0)) Species.ν := by
      apply ((integrable_indicator_iff c.measurableSet).mpr i).congr
      filter_upwards [b₀] with z hz
      by_cases a : z ∈ U
      · exact indicator_of_mem a _
      rw [indicator_of_notMem a,hz a]
    have a : ⇑(k.toL1 _) =ᵐ[Species.ν] ⇑(Y 0) := k.coeFn_toL1
    refine ⟨_,a,?_⟩
    filter_upwards [a,b₀] with z eq u
    intro m
    exact eq.trans (u (fun t => m t.2.2))
  exact h.total y ⟨e,p.2⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
