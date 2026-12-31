/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionDecrease

/-! # Uniform lower bounds for observations of the averaged release profile -/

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
namespace Forecast

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {P : MaxwellGroup.State →L[ℝ] G} {i : Fin 6}
  {x₁ x₂ : ℝ}

variable (d : Loaded b W S w Λ)

theorem average_increase (h : Visible (entry d) P) (r : i = 0 ∨ i = 2)
    (p : 0 ≤ s) (q : s < t) :
    Bright (entry d) P (Relaxation.average d.profile.data i t - Relaxation.average d.profile.data i s) := by
  have j := interval d.profile.data i p zero_le_one
  have k := interval d.profile.data i (p.trans q.le) zero_le_one
  rw [Relaxation.average,Relaxation.average,← intervalIntegral.integral_sub k j]
  apply bright_average (k.sub j)
  intro z v
  exact h.bright (Moment.response_increase d r (mul_nonneg p v.1.le) (mul_lt_mul_of_pos_right q v.1))

theorem average_ratio (h : Visible (entry d) P) (r : i = 0 ∨ i = 2)
    {z : ℝ} (j : 0 < z) (p : 0 < s) (q : s < t) :
    Bright (entry d) P (s⁻¹ • Relaxation.average d.profile.data i (s*z) -
      t⁻¹ • Relaxation.average d.profile.data i (t*z)) := by
  have m : IntervalIntegrable (fun y => s⁻¹ • Relaxation.response d.profile.data i (s*z*y)) volume 0 1 :=
    (interval d.profile.data i (mul_pos p j).le zero_le_one).smul s⁻¹
  have n : IntervalIntegrable (fun y => t⁻¹ • Relaxation.response d.profile.data i (t*z*y)) volume 0 1 :=
    (interval d.profile.data i (mul_pos (p.trans q) j).le zero_le_one).smul t⁻¹
  rw [Relaxation.average,Relaxation.average,← intervalIntegral.integral_smul,← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_sub m n]
  apply bright_average (m.sub n)
  intro y v
  simp only [mul_assoc]
  exact h.bright (Moment.response_ratio d r (mul_pos j v.1) p q)

theorem average_bright (h : Visible (entry d) P) (r : i = 0 ∨ i = 2) (p : 0 < s) :
    Bright (entry d) P (Relaxation.average d.profile.data i s) := by
  simpa only [Relaxation.average_zero,sub_zero] using average_increase d h r le_rfl p

theorem average_along (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    Along (entry d) (Relaxation.average d.profile.data i s) := (dominated_average d r p).1

theorem average_lower (h : Visible (entry d) P) (r : i = 0 ∨ i = 2) (p : 0 ≤ s) :
    ‖P (Relaxation.average d.profile.data i 1)‖ * min 1 s ≤ ‖P (Relaxation.average d.profile.data i s)‖ := by
  rcases lt_trichotomy 1 s with a|a|a
  · rw [min_eq_left a.le,mul_one]
    exact (h.norm_lt (average_along d r zero_le_one)
      (average_increase d h r zero_le_one a)).le
  · simp [← a]
  rw [min_eq_right a.le]
  rcases p.eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact norm_nonneg _
  have k := h.norm_lt
    ((average_along d r (mul_nonneg zero_le_one zero_le_one)).smul
      (inv_nonneg.mpr zero_le_one)) (average_ratio d h r zero_lt_one e a)
  rw [one_mul,inv_one,one_smul,mul_one,map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr p),inv_mul_eq_div] at k
  exact ((lt_div_iff₀ e).mp k).le

end Forecast

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
