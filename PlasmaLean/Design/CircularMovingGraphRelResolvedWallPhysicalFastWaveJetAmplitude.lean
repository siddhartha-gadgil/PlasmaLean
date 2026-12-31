/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetDragBound

/-! # Absolute projected amplitude and the angular response -/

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


open Relaxation

/-- Absolute amplitude of the actual launch coefficient in a
polarization. Its squared value times the SI factor is the coefficient
of the fourth power of time in the measured energy. -/
def amplitude (r : Physical d L hi α K) (D : Set Space) (e : Space) :=
  ‖Sensor.probe D e (coefficient r (α 0) (α 2))‖

theorem projected_rate (r₀ : Physical d L hi a K₀) :
    ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ D e, ‖e‖ = 1 →
      m*(α 0+α 2) * ‖Sensor.probe D e (entry d)‖ ≤
        amplitude r D e + ‖baseline r₀‖ := by
  obtain ⟨m,p,l⟩ := drag_observed d
  refine ⟨m,p,?_⟩
  intro α j K r D e n
  have c := (Sensor.probe D e).le_of_opNorm_le (probe_cap D n) (baseline r₀)
  rw [one_mul] at c
  refine (l D e _ (j 0) _ (j 2)).trans ?_
  have h := (norm_sub_le (Sensor.probe D e (coefficient r (α 0) (α 2)))
    (Sensor.probe D e (baseline r₀))).trans (add_le_add le_rfl c)
  rw [← map_sub,coefficient,baseline_unique r₀ r,add_sub_cancel_right] at h
  exact h

theorem regular_bound (d : Loaded b W S w Λ) (h : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ B > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) 10,
      ‖(t^2)⁻¹ • regular r t‖ ≤ B := by
  obtain ⟨B,p,k⟩ := uniform_quadratic d h hi
  refine ⟨B,p,?_⟩
  intro α u K r t i
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (k α u r t (Ioc_subset_Icc_self i)).1
    (by positivity : 0 ≤ (t^2)⁻¹)).trans_eq ?_
  have := i.1
  field_simp

theorem projected_ceiling (r : Physical d L hi α K)
    (n : ‖e‖ = 1) (l : ∀ i, 0 ≤ α i) (p : 0 < t)
    (u : ‖(t^2)⁻¹ • regular r t‖ ≤ C) :
    t * ‖Sensor.probe D e (signature r t)‖ ≤ 2*(t*C + ‖Sensor.probe D e (entry d)‖) := by
  let P := Sensor.probe D e
  let W := Relaxation.secant d.profile.data (α 0) (α 2) t
  have c := (P.le_of_opNorm_le (probe_cap D n) ((t^2)⁻¹ • regular r t))
  rw [one_mul] at c
  have a := c.trans u
  rw [driven r p,map_sub] at a
  have g : ‖P (divided r t)‖ ≤ C + ‖P W‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add a le_rfl)
  have j : t * ‖P W‖ ≤ ‖P (entry d)‖ := by
    unfold W
    rw [Relaxation.secant,map_smul,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr p).le,mul_inv_cancel_left₀ p.ne']
    exact dominated_profile D e d (mul_nonneg p.le (l 0)) (mul_nonneg p.le (l 2))
  rw [signature,probe_project,show normalizedChange r t = (-2:ℝ) • divided r t from rfl,
    map_smul,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g p.le).trans ?_) (by norm_num)
  rw [mul_add]
  exact add_le_add_right j _

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
