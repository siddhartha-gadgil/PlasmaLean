/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimTrace

/-! # The tritium velocity law at finite and saturated exposures -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (a : Spectrum) (d : Loaded b W S w Λ)
def seedAt (s : ℝ) := if 1 ∈ a.lost then resting d else orbit d (a.k 1*s)

theorem seed_test (h : 0 ≤ s) : TestProfile (seedAt a d s) := by
  unfold seedAt
  split
  · exact resting_test d
  exact orbit_test d (mul_nonneg (a.pos 1) h)

theorem seed_cap (h : 0 ≤ s) (z : Species.Phase) :
    seedAt a d s z ∈ Icc 0 (b.C*b.K) := by
  unfold seedAt
  split
  · exact (resting_bound d z).1
  exact fuel_cap d (mul_nonneg (a.pos 1) h) z

theorem seed_input (p : b.Q ≤ L) (h : 0 ≤ s) : Input L (seedAt a d s) := by
  unfold seedAt
  split
  · exact resting_input d p
  exact orbit_input d p (mul_nonneg (a.pos 1) h)

theorem resting_even (z p : Space) :
    resting d (z,1,-p) = resting d (z,1,p) := by
  simp [resting,piece_sign,Angular.parity]

theorem seed_eq (s : ℝ) (z : Species.Phase) (j : z.2.1 ≠ 1) :
    seedAt a d s z = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) z := by
  unfold seedAt
  split
  · exact ite_eq_right j
  exact orbit_fixed d _ z j

theorem seed_even (s : ℝ) (z p : Space) :
    seedAt a d s (z,1,-p) = seedAt a d s (z,1,p) := by
  unfold seedAt
  split
  · exact resting_even d z p
  rw [orbit_eq d (a.k 1*s) (z,1,-p),orbit_eq d (a.k 1*s) (z,1,p),orbit_zero,Tritium.even_T,resting_even]
  simp

theorem seed_upper (h : 0 ≤ s) (z : Species.Phase) :
    seedAt a d s z ≤ resting d z + orbit d 0 z := by
  have j := (resting_bound d z).1.1
  have i := (fuel_cap d (s:=0) le_rfl z).1
  unfold seedAt
  split
  · exact le_add_of_nonneg_right i
  rw [orbit_eq]
  have n : Real.exp (-(6/‖z.2.2‖^3)*(a.k 1*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (mul_nonneg (a.pos 1) h))
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (sub_le_self _ j)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_left i n)) _

theorem speed_limit (h : 0 ≤ s) (z : Space) :
    1000000 * (∫ p, seedAt a d s (z,1,p) * speedSq p) ≤ 6 * total d z := by
  have b := speed_integrable (launch_test d.profile.data) z
  have i := integral_mono (speed_integrable (seed_test a d h) z)
    ((speed_integrable (resting_test d) z).add b) (fun p => by
      rw [Pi.add_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (by simpa only [orbit_zero] using seed_upper a d h (z,1,p)) (speedSq_nonneg p))
  rw [integral_add' (speed_integrable (resting_test d) z) b,resting_speed] at i
  linarith only [i,tritium_trace d z]

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
