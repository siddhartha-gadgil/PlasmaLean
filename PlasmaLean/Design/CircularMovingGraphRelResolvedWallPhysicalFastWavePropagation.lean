/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWavePacket

/-! # Uniform linear cost of propagating any angular deficit -/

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

open Onset.Relaxation

theorem group_change {U V : MaxwellGroup.State}
    (g : Graph U V) (p : 0 ≤ s) :
    ‖MaxwellGroup.free s U - U‖ ≤ ‖V‖ * s := by
  have z := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun y => MaxwellGroup.free y U) (f':=fun y => MaxwellGroup.free y V)
    (a:=0) (b:=s) (C:=‖V‖) (fun y _ => (g.derivative y).hasDerivWithinAt)
    (fun y _ => (MaxwellGroup.free y).norm_map V |>.le) s (right_mem_Icc.mpr p)
  rwa [free_zero,sub_zero] at z

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)

theorem deficit_change :
    ∃ B > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ t ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) t,
      ‖MaxwellGroup.free (t-s) (Relaxation.deficit l α s) -
        Relaxation.deficit l α s‖ ≤ B * (t-s) := by
  obtain ⟨B,p,k⟩ := Moment.uniform_generator l
  refine ⟨B+B,by positivity,?_⟩
  intro α a t _ s i
  have m (j : Fin 6) : ‖MaxwellGroup.free (t-s) (Relaxation.response l j (α j*s)) -
      Relaxation.response l j (α j*s)‖ ≤ B*(t-s) := by
    obtain ⟨V,h,z⟩ := k j _ (mul_nonneg (a j) i.1)
    have n := sub_nonneg.mpr i.2
    exact (group_change h n).trans (mul_le_mul_of_nonneg_right z n)
  rw [Relaxation.deficit,map_add,add_sub_add_comm,add_mul]
  exact (norm_add_le ..).trans (add_le_add (m 0) (m 2))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
