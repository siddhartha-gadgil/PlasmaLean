/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetVirial

/-! # Current moment at the edge without extending the measured solution -/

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

open LaunchStress Mollifier.Residual

theorem launch_force (r : Physical d L hi α K) (m : b.Q ≤ L) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, launchReaction r (y,u) = 0) →
      ∀ e : Space, ⟪e,readE (baseline r y)⟫ =
        chargeUnit ε * Velocity.response (calibrated x) Y G y e := by
  intro Y G
  obtain ⟨_,_,b⟩ := angular_cylinder d.profile.data
  filter_upwards [toCurrent_eq (chargeUnit ε) L (driver_mem r),
    Onset.sections (driver_mem r)] with y k j z e
  have i := (section_bound (chargeUnit ε) L j).1
  unfold baseline
  rw [k,currentPart,← readE.integral_comp_comm i,← integral_inner (readE.integrable_comp i),
    ← Velocity.transport d.profile.data (fun u => (initial_scale d u).1)
      (initial_symm d) G y e]
  apply integral_congr_ae
  filter_upwards [z] with t a
  rw [cutoffWeight]
  by_cases u : t ∈ CapLocal.slab L
  · rw [indicator_of_mem u]
    change ⟪e,readE (driver r (y,t) • (charges (chargeUnit ε) t.1 •
        electricMap (Average.V (masses t.1) t.2)))⟫ = _
    rw [driver,Pi.sub_apply,a,zero_sub,map_smul,map_smul,read_source,
      real_inner_smul_right,real_inner_smul_right,Velocity.mobility,neg_mul]
  have w := (b 0 0 (y,t) (fun h =>
    u ⟨trivial,closedBall_subset_closedBall (margin m) h.2.2⟩)).2
  rw [Angular.angular_zero] at w
  rw [indicator_of_notMem u,smul_zero,map_zero,inner_zero_right,Angular.advect,w]
  simp

theorem projection (σD σE : ℝ) (r : Physical d L hi α K) (p : b.Q ≤ L) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    let A := coefficient r (σD) (σE)
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, launchReaction r (y,u) = 0) →
      ∀ e : Space, ⟪e,readE (A y)⟫ = chargeUnit ε * Velocity.response (calibrated x) Y G y e -
        Reciprocal.dragSum x (σD) (σE) (Y.scale y) * ⟪e,Y.current y⟫ := by
  intro Y G A
  let D := scatter d.profile.data 0
  let E := scatter d.profile.data 2
  obtain ⟨z,m⟩ := exists_current d
  have q := (current_active d.profile.data z m).1
  filter_upwards [launch_force r p,scatter_ae d.profile.data 0,scatter_ae d.profile.data 2,
    Lp.coeFn_add (σD • D + σE • E) (baseline r),
    Lp.coeFn_add (σD • D) (σE • E), Lp.coeFn_smul (σD) D,Lp.coeFn_smul (σE) E]
    with y u i j k n t s l e
  obtain ⟨v,w⟩ := exact_coefficients d.profile.data q y
  change ⟪e,readE ((σD • D + σE • E + baseline r) y)⟫ = _
  change D y = _ at i
  change E y = _ at j

  rw [k,Pi.add_apply,n,Pi.add_apply,t,s,Pi.smul_apply,Pi.smul_apply,i,j,v,w]
  simp only [map_add,map_smul,map_neg,read_source,inner_add_right,real_inner_smul_right,
    inner_neg_right,u l e,Reciprocal.dragSum,Y,G]
  ring

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
