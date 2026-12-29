/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorZone
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPulse

/-! # Fixed density weights for the two launch regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b D : ℝ} (d : Device τ b)

/-- Reference electron count before the common factor of 10²⁰. -/
def bulk (D : ℝ) := coreMass d D + shellMass d D

/-- The core share of the initial electrons in the reference volumes. -/
def coreWeight := coreMass d 1 / bulk d 1

theorem bulk_pos (p : 0 < D) : 0 < bulk d D :=
  add_pos_of_pos_of_nonneg (core_pos d p) (shell_nonneg d p)

theorem bulk_scale : bulk d D = D^3*bulk d 1 := by
  unfold bulk coreMass shellMass
  ring

theorem coreWeight_range : coreWeight d ∈ Icc 0 1 := by
  have p : (0:ℝ) < 1 := by norm_num
  have h := bulk_pos d p
  exact ⟨(div_pos (core_pos d p) h).le,
    (div_le_one h).mpr (le_add_of_nonneg_right (shell_nonneg d p))⟩

theorem weighted (D X Y : ℝ) :
    bulk d D * (coreWeight d*X+(1-coreWeight d)*Y) =
      coreMass d D*X + shellMass d D*Y := by
  have a : bulk d D * coreWeight d = coreMass d D := by
    rw [bulk_scale,coreWeight,mul_assoc,mul_div_cancel₀ _ (bulk_pos d (by norm_num : (0:ℝ) < 1)).ne']
    unfold coreMass
    ring
  rw [mul_add,← mul_assoc,← mul_assoc,a,mul_sub,mul_one,a,bulk,add_sub_cancel_left]

theorem convex_bound {u v w : ℝ} (i : w ∈ Icc 0 1)
    (x : |u| ≤ 1) (y : |v| ≤ 1) : |w*u+(1-w)*v| ≤ 1 := by
  have a := sub_nonneg.mpr i.2
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg i.1,abs_of_nonneg a]
  linarith only [mul_le_mul_of_nonneg_left x i.1,mul_le_mul_of_nonneg_left y a]

theorem quotient_error {A U F V Δ : ℝ} (p : 0 < A)
    (s : Δ ≤ A/2) (a : |U-A| ≤ Δ) (f : |F-A*V| ≤ Δ) (h : |V| ≤ 1) :
    |F/U-V| ≤ 4*Δ/A := by
  have u : A/2 ≤ U := by linarith only [(abs_le.mp a).1,s]
  have q := (half_pos p).trans_le u
  have r : |(U-A)*V| ≤ Δ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by simpa using a)
  have g : |F/U-V| * U ≤ 2*Δ := by
    rw [← abs_of_pos q,← abs_mul,abs_of_pos q,sub_mul,div_mul_cancel₀ _ q.ne']
    rw [show F-V*U = F-A*V - (U-A)*V by ring]
    exact (abs_sub ..).trans (by linarith only [f,r])
  rw [le_div_iff₀ p]
  linarith only [g,mul_le_mul_of_nonneg_left u (abs_nonneg (F/U-V))]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
