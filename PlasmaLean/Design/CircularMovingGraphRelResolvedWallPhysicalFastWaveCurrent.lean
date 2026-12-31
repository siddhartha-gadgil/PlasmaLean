/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastPulse
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationShare

/-! # Current of a fixed-device evolution and its isotropic limit -/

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


theorem current_cap (r : Physical d L hi α K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ‖-r.evolution.J t‖ ≤ currentBound b Λ L := by
  filter_upwards [r.traces.slices,r.evolution.whole.current] with t g c
  apply compact_cap
  filter_upwards [g,c,Lp.coeFn_neg (r.evolution.J t)] with z j k l
  change (r.evolution.J t) z = cellFlow masses (charges (Spatial.chargeUnit ε))
    (Transport.stateAt L r.evolution.g t z) at k
  rw [l,Pi.neg_apply,k,← j,norm_neg,neg_eq_zero]
  refine ⟨(flow_cap _ _).trans (mul_le_mul_of_nonneg_right
    (cellCap_le (r.traces.box _ _) (r.traces.support _ _)) (norm_nonneg _)),?_⟩
  intro n
  rw [r.traces.spatial _ _ n]
  exact norm_le_zero_iff.mp ((flow_cap _ 0).trans (by simp))

theorem current_eq (r : Physical d L hi α K) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
    ∀ Z : Species.Phase → ℝ, MemLp Z 2 Species.ν →
    (∀ᵐ z, ∀ᵐ p ∂Species.μ, Z (z,p) = r.cells t z p) →
    r.evolution.J t = toCurrent (Spatial.chargeUnit ε) L Z := by
  filter_upwards [r.traces.slices,r.evolution.whole.current] with t g c Z z m
  apply Lp.ext
  filter_upwards [g,c,toCurrent_eq (Spatial.chargeUnit ε) L z,m] with x j k l i
  unfold Transport.stateAt at j
  rw [k,Pulse.sourceMoment,← j,l,currentPart]
  apply integral_congr_ae
  filter_upwards [i,r.traces.support t x] with p y s
  rw [y,cutoffWeight]
  by_cases h : p.2 ∈ closedBall (0:Space) L
  · rw [indicator_of_mem (show p ∈ CapLocal.slab L from ⟨mem_univ _,h⟩)]
  rw [s h,zero_smul,zero_smul]

theorem even_current (q L₁ : ℝ) (j : Isotropic d L hi Y) (u : t ∈ Icc (0:ℝ) 10) :
    toCurrent q L₁ ⇑(Y t) = 0 := by
  let F : Species.Phase → ℝ :=
    fun z => (Y t z + Y t (z.1,z.2.1,-z.2.2))/2
  have x : F =ᵐ[Species.ν] ⇑(Y t) := by
    filter_upwards [j.radial t u (LinearIsometryEquiv.neg ℝ)] with z h
    change Y t (z.1,z.2.1,-z.2.2) = Y t z at h
    unfold F
    rw [h]
    ring
  have a := Lp.memLp (Y t)
  have g := a.ae_eq x.symm
  have n : toCurrent q L₁ F = 0 := by
    apply Relaxation.zero_even q L₁ g
    intro z i p
    simp [F,add_comm]
  rw [← n]
  apply Lp.ext
  filter_upwards [toCurrent_eq q L₁ a,toCurrent_eq q L₁ g,
    Measure.ae_ae_of_ae_prod x] with z v u y
  rw [v,u,currentPart,currentPart]
  exact integral_congr_ae (y.mono fun _ e => by dsimp only; rw [e])

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
