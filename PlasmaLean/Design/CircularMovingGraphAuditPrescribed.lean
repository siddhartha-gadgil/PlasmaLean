/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSigned
public import PlasmaLean.Design.CircularMovingGraphAxisAuditPeriod
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditMinimum
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMinimum
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditLift

/-! # Strict minimum for named collars on the signed finite-coil family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

/-- A prescribed lift works for every fixed choice of admissible normal
collars. All common lifts with the same values on both sheets
describe the same physical trials, including their energy and masses. -/
def NamedMinimum (μ p q : ℝ) : WallConclusion := fun v H i o Ψ W C =>
  Audit.Minimum v H μ p q i o Ψ W C ∧
  (∀ t : Audit.Collars Ψ i o W, Audit.Prescribed v H μ p q i o Ψ W C t) ∧
  (∀ t : Audit.Collars Ψ i o W, Audit.LiftFree v H μ p q i o Ψ W C t) ∧
  ∀ f g V X Φ T, Motion i o Ψ W f g V Φ → Motion i o Ψ W f g X T →
    Audit.FreeIndependent v H W Φ T ∧ ∀ γ : ℝ, ∀ r : Trial v W γ,
    ∃ s : Trial v W γ, Audit.SameTrial H μ p q V X Φ T r s

/-- Signed cancellation, unit-circle readings, a fixed conductor,
linear evolution and the strict physical minimum are simultaneous.
For the positive-speed parametrizations, simultaneous measurements and
both zero periods use AxisAudit.CenteredPair.slopes.
For the generator use WallLinear.Audit.generator. -/
theorem coil_wall_prescribed (μ p q τ b : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) (pb : 0 < b) :
    VesselFamily μ p q τ b (fun v H i o Ψ W C =>
      Meridian.Signed μ τ v H i o Ψ W C ∧
      MemLp v.correction.Y 2 (volume.restrict (core v.S v.w)ᶜ) ∧
      NamedMinimum μ p q v H i o Ψ W C) := by
  apply vessel_family μ p q τ b hp pq qh pt pb
  intro K l j A B D E v H i o Ψ W U V Z C u _ small outer globalB
  refine ⟨Meridian.signed u small outer,v.finite,Audit.minimum u hp pq qh,
    Audit.prescribed u hp pq qh,Audit.lift_free u globalB hp pq qh,?_⟩
  intro f g Y X Φ T w z
  exact ⟨Audit.free_independent u globalB w z,fun _ => Audit.free_transfer u w z globalB⟩


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
