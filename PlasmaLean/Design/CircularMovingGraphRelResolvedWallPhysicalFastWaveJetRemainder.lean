/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetDrive

/-! # Uniform additive second-order correction to the nonlinear angular layer -/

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

theorem shifted_velocity (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), Angular.six α*t ≤ c →
      ‖velocity r t - (Relaxation.profile d.profile.data (α 0*t) (α 2*t) -
        (t/2) • baseline r₀)‖ ≤ η*t := by
  obtain ⟨c,q,l⟩ := source_approximation r₀ h p
  refine ⟨c,q,?_⟩
  intro α P K r t pt ht
  have a : IntervalIntegrable (Relaxation.deficit d.profile.data α) volume 0 t :=
    (interval d.profile.data 0 (P 0) pt.le).add (interval d.profile.data 2 (P 2) pt.le)
  have b : IntervalIntegrable (fun s : ℝ => s • baseline r₀) volume 0 t :=
    (continuous_id.smul continuous_const).intervalIntegrable 0 t
  have z := propagated_error pt
    (r.evolution.whole.timeInt.neg.intervalIntegrable.sub intervalIntegrable_const)
    (a.sub b) (l α P r t pt ht)
  rw [intervalIntegral.integral_sub a b,intervalIntegral.integral_smul_const,
    integral_id,smul_sub,← profile_scaled d.profile.data pt P,smul_smul,
    show t⁻¹ * ((t^2 - 0^2)/2) = t/2 by field_simp; ring] at z
  rw [velocity_eq r pt.le]
  exact z

/-- The second-order term remaining after the complete angular profile
is removed is the same as for zero scattering. The error here tends to
zero absolutely, even when the active rates diverge. -/
theorem shifted_limit (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), Angular.six α*t ≤ c →
      ‖(t^2)⁻¹ • regular r t - jet r₀ 0 0‖ ≤ η := by
  obtain ⟨c,q,l⟩ := shifted_velocity r₀ h p
  refine ⟨c,q,?_⟩
  intro α P K r t pt ht
  have z := mul_le_mul_of_nonneg_left (l α P r t pt ht) pt.le
  nth_rw 1 [← Real.norm_of_nonneg pt.le] at z
  rw [← norm_smul,smul_sub,velocity,smul_inv_smul₀ pt.ne',smul_sub,← sub_add,
    smul_smul] at z
  rw [jet_zero,← inv_smul_smul₀ (pow_ne_zero 2 pt.ne') ((-2:ℝ)⁻¹ • baseline r₀),
    ← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < t^2),smul_smul,
    show t^2 * (-2:ℝ)⁻¹ = -(t*(t/2)) by ring,neg_smul,sub_neg_eq_add,
    show t^2 * η = t*(η*t) by ring]
  exact z

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
