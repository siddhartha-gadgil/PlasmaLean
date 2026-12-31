/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeLimit

/-! # Localizing a global quadratic error to a finite window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



theorem Across.window {f : Space → ℝ} (x : Across f H) (p : 0 ≤ H)
    (m : volume D ≠ ⊤) :
    |∫ z in D, f z| ≤ H * Real.sqrt (volume.real D) := by
  let μ := volume.restrict D
  have fi : IsFiniteMeasure μ :=
    ⟨by rw [show μ = volume.restrict D from rfl,Measure.restrict_apply_univ]; exact m.lt_top⟩
  have i := x.mem.restrict D
  have j : MemLp (fun _ => (1:ℝ)) 2 μ := memLp_const _
  have t := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    Real.HolderConjugate.two_two (f:=fun z => ‖f z‖) (g:=fun _ => (1:ℝ))
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => zero_le_one)
    (by simpa using! i.norm) (by simpa using! j)
  simp only [mul_one,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at t
  have r : (∫ z in D, f z^2) ≤ H^2 :=
    (setIntegral_le_integral x.mem.integrable_sq (ae_of_all _ fun z => sq_nonneg _)).trans x.square
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (t.trans ?_)
  have e : (∫ _ : Space, (1:ℝ) ∂μ) = volume.real D := by
    rw [show μ = volume.restrict D from rfl,setIntegral_const,smul_eq_mul,mul_one]
  rw [e]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt r).trans_eq (Real.sqrt_sq p)) (by positivity)

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
