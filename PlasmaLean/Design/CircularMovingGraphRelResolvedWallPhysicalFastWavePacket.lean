/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveLoss

/-! # Rate-independent regularity of current pulses -/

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
namespace Moment
variable {X : Species.Phase → ℝ} {G : Species.Momentum → Space}

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)

def packet (_l : SpatialLaunch Z₀ q R G₀ K Ω Y₀) (z : Species.Phase) :=
  piece Z₀ q Y₀ .dipole z.2.1 z.1 z.2.2

theorem packet_test : TestProfile (packet l) := by
  refine ⟨fun i => (piece_smooth l .dipole i).of_le (by simp),?_⟩
  obtain ⟨A,_,h⟩ := piece_ball l
  apply HasCompactSupport.intro (cylinder_compact A R)
  intro z n
  by_contra y
  have v := h .dipole z.2.1 z.1 z.2.2 (show packet l z ≠ 0 from y)
  exact n ⟨mem_closedBall_zero_iff.mpr v.1,mem_univ _,mem_closedBall_zero_iff.mpr v.2⟩

theorem packet_read (i : Fin 6) (h : 0 ≤ s) :
    ∀ᵐ x, Relaxation.response l i s x =
      injection (Velocity.moment (packet l) (masked q i s) x) := by
  have c := packet_test l
  filter_upwards [toCurrent_eq q R (lost_mem l i h)] with x z
  have m : Integrable (fun p => packet l (x,p) • masked q i s p) Species.μ := by
    apply ((c.continuous.comp (continuous_const.prodMk continuous_id)).smul
      (masked_cont _ _ h)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (c.compact.isCompact.image continuous_snd)
    intro p n
    have v : (x,p) ∉ tsupport (packet l) := fun j => n ⟨_,j,rfl⟩
    change packet l (x,p) • masked q i s p = 0
    rw [image_eq_zero_of_notMem_tsupport v,zero_smul]
  rw [Relaxation.response,z,Velocity.moment,← injection.integral_comp_comm m,currentPart]
  apply integral_congr_ae
  filter_upwards with p
  rw [radial_cut l,masked,map_smul,map_smul,base_eq,smul_smul,Relaxation.radial,
    packet,mul_comm]

/-- The angular relaxation channel has one bound on the Maxwell
generator over every nonnegative exposure. No kinetic cutoff stays
inside the derivative. -/
theorem uniform_generator :
    ∃ B > (0:ℝ), ∀ (i : Fin 6) (s : ℝ), 0 ≤ s →
      ∃ V : MaxwellGroup.State, Graph (Relaxation.response l i s) V ∧ ‖V‖ ≤ B := by
  obtain ⟨B,p,m⟩ := generators (packet_test l) (norm_nonneg (charges q))
  exact ⟨B,p,fun i s h => m (masked q i s) (masked_cont _ _ h) (masked_bound _ _ h)
    _ (packet_read l i h)⟩

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
