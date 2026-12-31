/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRemainder
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationVisiblePeak
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationWindow

/-! # Uniform relative errors in the presence of blind polarizations -/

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

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Relaxation

/-- A continuous linear observation from a finite-dimensional parameter
space admits uniformly bounded representatives modulo its invisible subspace. -/
theorem lift_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space →L[ℝ] E) :
    ∃ C > (0:ℝ), ∀ e, ∃ y, A y = A e ∧ ‖y‖ ≤ C*‖A e‖ := by
  let f := A.toLinearMap
  obtain ⟨g,p⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict f)
  let B := g.toContinuousLinearMap
  refine ⟨‖B‖+1,by positivity,?_⟩
  intro e
  let x := f.rangeRestrict e
  have h : f.rangeRestrict (g x) = x := DFunLike.congr_fun p x
  exact ⟨g x,congrArg Subtype.val h,B.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) x⟩

/-- Absolute operator convergence is relative in all directions when the
kernel of the limiting map stays invisible to every approximating map. -/
theorem uniform_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Space →L[ℝ] E} {f : ℝ → Space →L[ℝ] E}
    (u : Tendsto f (𝓝[>] 0) (𝓝 A))
    (z : ∀ s > (0:ℝ), ∀ e, A e = 0 → f s e = 0) (p : 0 < η) :
    ∃ c > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) c, ∀ e, ‖f s e - A e‖ ≤ η*‖A e‖ := by
  obtain ⟨C,j,k⟩ := lift_read A
  obtain ⟨c,a,b⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (u.eventually (ball_mem_nhds _ (div_pos p j)))
  refine ⟨c,a,?_⟩
  intro s h e
  obtain ⟨y,i,l⟩ := k e
  have q := z s h.1 (e-y) (by rw [map_sub,i,sub_self])
  rw [map_sub] at q
  have m : dist (f s) A < η/C := b h
  rw [dist_eq_norm] at m
  have r := (f s-A).le_of_opNorm_le m.le y
  change ‖f s y - A y‖ ≤ η/C * ‖y‖ at r
  rw [← sub_eq_zero.mp q,i] at r
  exact r.trans ((mul_le_mul_of_nonneg_left l (div_pos p j).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ j.ne']))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
