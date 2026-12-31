/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRead

/-! # Relative angular response with both active channels -/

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

/-- Simultaneous linearization to relative precision on every tested
direction. No assumption that any particular direction is visible. -/
def Precise (d : Loaded b W S w Λ) (D : Set Space) (η c : ℝ) :=
  ∀ (i : Fin 6), i = 0 ∨ i = 2 → ∀ s ∈ Ioc (0:ℝ) c, ∀ e : Space,
    ‖Sensor.probe D e (s⁻¹ • Relaxation.average d.profile.data i s -
      Relaxation.slope d.profile.data i)‖ ≤
      η * ‖Sensor.probe D e (Relaxation.slope d.profile.data i)‖

theorem precise_fixed (d : Loaded b W S w Λ) (p : 0 < η) :
    ∃ c > (0:ℝ), Precise d D η c := by
  obtain ⟨a,j,h⟩ := slope_relative D d (i:=0) (.inl rfl) p
  obtain ⟨b,k,l⟩ := slope_relative D d (i:=2) (.inr rfl) p
  refine ⟨min a b,lt_min j k,?_⟩
  intro i r s g
  rcases r with rfl|rfl
  · exact h s (Ioc_subset_Ioc_right (min_le_left ..) g)
  exact l s (Ioc_subset_Ioc_right (min_le_right ..) g)

theorem Precise.channel {D : Set Space} (h : Precise d D η C)
    {i : Fin 6} (r : i = 0 ∨ i = 2) (q : 0 < t) (j : 0 ≤ s)
    (k : t*s ≤ C) (e : Space) :
    ‖Sensor.probe D e (t⁻¹ • Relaxation.average d.profile.data i (t*s) -
      s • Relaxation.slope d.profile.data i)‖ ≤
      η * ‖Sensor.probe D e (s • Relaxation.slope d.profile.data i)‖ := by
  rcases j.eq_or_lt with y | y
  · simp [← y,Relaxation.average_zero]
  have z := mul_le_mul_of_nonneg_left (h i r _ ⟨mul_pos q y,k⟩ e) (norm_nonneg s)
  rw [← norm_smul,mul_left_comm ‖s‖ η,← norm_smul,← map_smul,← map_smul,smul_sub,
    smul_smul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ y.ne',one_mul] at z
  exact z

theorem channel_norm {A B : MaxwellGroup.State}
    (a : Along (entry d) A) (b : Along (entry d) B) :
    ‖Sensor.probe D e A‖ + ‖Sensor.probe D e B‖ ≤ 2 * ‖Sensor.probe D e (A+B)‖ := by
  by_cases h : Sensor.probe D e (entry d) = 0
  · rw [probe_vanishes a h,probe_vanishes b h,norm_zero,zero_add]
    positivity
  have j := visible_probe h
  rw [two_mul]
  exact add_le_add (j.norm_le a (by rwa [add_sub_cancel_left]))
    (j.norm_le b (by rwa [add_sub_cancel_right]))

theorem Precise.angular {D : Set Space} (h : Precise d D η C) (p : 0 ≤ η)
    (q : 0 < t) (s : ∀ i, 0 ≤ α i) (k : Angular.six α*t ≤ C) (e : Space) :
    ‖Sensor.probe D e (Relaxation.secant d.profile.data (α 0) (α 2) t -
      Relaxation.tangent d.profile.data (α 0) (α 2))‖ ≤
      η * (2 * ‖Sensor.probe D e (Relaxation.tangent d.profile.data (α 0) (α 2))‖) := by
  have f (i : Fin 6) : t * α i ≤ C := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      ((norm_le_pi_norm α i).trans (le_max_right _ _))) q.le).trans k
  rw [Relaxation.secant,Relaxation.profile,Relaxation.tangent,smul_add,
    add_sub_add_comm,map_add]
  refine (norm_add_le ..).trans ((add_le_add
    (h.channel (.inl rfl) q (s 0) (f 0) e)
    (h.channel (.inr rfl) q (s 2) (f 2) e)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (channel_norm D e
    (((forward_scatter d (.inl rfl)).along.smul (by norm_num : 0 ≤ (2:ℝ)⁻¹)).smul (s 0))
    (((forward_scatter d (.inr rfl)).along.smul (by norm_num : 0 ≤ (2:ℝ)⁻¹)).smul (s 2))) p

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
