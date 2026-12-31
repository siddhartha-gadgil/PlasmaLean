/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMajorant

/-! # Exact angular-damping remainder by reflection -/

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
namespace Interior
variable {D : Matched.Seed} {j y : Space} {m l a δ : ℝ}

theorem test_exact (s : ℝ) (g : Invariant D.packet.f) (m l : ℝ) (j : Space) :
    (∫ y, deficitWeight s ‖y‖ * radialTest D m l j y) = ‖j‖^2 * lag D m l s := by
  let e := Layer.axis 0
  let R := (ℝ ∙ (j - ‖j‖ • e))ᗮ.reflection
  have k : R j = ‖j‖ • e := Submodule.reflection_sub
    (by rw [norm_smul,Layer.unit_axis,Real.norm_of_nonneg (norm_nonneg _),mul_one])
  have t (y : Space) : deficitWeight s ‖y‖ * radialTest D m l j y =
      ‖j‖^2 * (deficitWeight s ‖R y‖ * radialTest D m l e (R y)) := by
    have q := g (l⁻¹ • R y) (l⁻¹ • y) (by rw [norm_smul,norm_smul,R.norm_map])
    have h := R.inner_map_map j y
    rw [k,real_inner_smul_left] at h
    simp only [radialTest,q,R.norm_map,Collision.H,← h]
    ring
  rw [lag,← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun y => deficitWeight s ‖y‖ * radialTest D m l (Layer.axis 0) y),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall t)

theorem weighted_exact (g : Invariant D.packet.f)
    (h : Integrable (Relaxation.weighted D a l m j (deficitWeight s))) :
    (∫ y, Relaxation.weighted D a l m j (deficitWeight s) y) = (a * lag D m l s) • j := by
  by_cases k : j = 0
  · simp [k,Relaxation.weighted,Onset.drag]
  obtain ⟨r,e⟩ := weighted_parallel g h
  have t : r * ‖j‖^2 = (a * lag D m l s) * ‖j‖^2 := by
    rw [show r * ‖j‖^2 = ⟪j,r • j⟫ by rw [real_inner_smul_right,real_inner_self_eq_norm_sq],
      e,← integral_inner h,
      show a * lag D m l s * ‖j‖^2 =
        a * (‖j‖^2 * lag D m l s) by ring,
      ← test_exact s g m l j,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [Relaxation.weighted,real_inner_smul_right,Onset.drag,real_inner_smul_right,radialTest]
    ring
  rw [← e,mul_right_cancel₀ (by positivity : ‖j‖^2 ≠ 0) t]

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
