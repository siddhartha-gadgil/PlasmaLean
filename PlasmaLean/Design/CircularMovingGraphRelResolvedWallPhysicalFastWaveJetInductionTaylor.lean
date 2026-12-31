/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionGraph

/-! # Uniform Maxwell Taylor remainder on all release dipoles -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

theorem taylor_graph {U V : MaxwellGroup.State}
    (g : Graph U V) (p : 0 ≤ s)
    (h : ∀ t ∈ Icc (0:ℝ) s, ‖MaxwellGroup.free t V - V‖ ≤ η) :
    ‖MaxwellGroup.free s U - U - s • V‖ ≤ η*s := by
  have z := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun y : ℝ => MaxwellGroup.free y U - U - y • V)
    (f':=fun y : ℝ => MaxwellGroup.free y V - V)
    (a:=0) (b:=s) (C:=η) (fun y _ =>
      (by simpa [Pi.sub_def] using (((g.derivative y).sub_const U).sub
        ((hasDerivAt_id' y).smul_const V)).hasDerivWithinAt))
    (fun t w => h t (Ico_subset_Icc_self w)) s (right_mem_Icc.mpr p)
  simpa [free_zero] using z

theorem free_induced (i : Fin 6) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ u : ℝ≥0∞, ∀ s ∈ Icc (0:ℝ) c,
      ‖MaxwellGroup.free s (induced l i u) - induced l i u‖ ≤ η := by
  have j := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_range (induced_cont l i))
  obtain ⟨δ,h,g⟩ := Metric.uniformContinuousOn_iff.mp
    (j.uniformContinuousOn_of_continuous MaxwellGroup.free_joint.continuousOn) η p
  refine ⟨min 1 (δ/2),⟨lt_min zero_lt_one (half_pos h),min_le_left ..⟩,?_⟩
  intro u s k
  have q : induced l i u ∈ range (induced l i) := mem_range_self u
  have y : dist (s,induced l i u) (0,induced l i u) < δ := by
    rw [Prod.dist_eq,dist_zero_right,dist_self,max_eq_left (norm_nonneg _),
      Real.norm_of_nonneg k.1]
    exact lt_of_le_of_lt (k.2.trans (min_le_right ..)) (half_lt_self h)
  have a := g (s,induced l i u) ⟨⟨k.1,k.2.trans (min_le_left ..)⟩,q⟩
    (0,induced l i u) ⟨⟨le_rfl,zero_le_one⟩,q⟩ y
  simpa [free_zero,dist_eq_norm] using a.le

theorem taylor_response (i : Fin 6) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ u ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) c,
      ‖MaxwellGroup.free s (Relaxation.response l i u) - Relaxation.response l i u -
        s • induced l i (ENNReal.ofReal u)‖ ≤ η*s := by
  obtain ⟨c,k,e⟩ := free_induced l i p
  exact ⟨c,k,fun u j _ h => taylor_graph (induced_graph l i j) h.1 fun t y =>
    e _ t ⟨y.1,y.2.trans h.2⟩⟩

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
