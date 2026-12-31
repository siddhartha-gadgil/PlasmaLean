/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetJoules

/-! # Growth of the total quartic coefficient on a fixed physical device -/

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


theorem some_polarization (d : Loaded b W S w Λ) :
    ∃ e : Space, ‖e‖ = 1 ∧ rateRead d (Sensor.rim v w Λ 1) e ≠ 0 := by
  let Y := J.state w Λ (S (w/Λ))
  obtain ⟨z,h⟩ := exists_current d
  let e := ‖Y.current z‖⁻¹ • Y.current z
  have u : ‖Y.current z‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨e,?_,?_⟩
  · unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ u]
  intro q
  have l := mixed_kernel d (Sensor.rim v w Λ 1) e (σ:=0) ⟨le_rfl,zero_le_one⟩
    (by simp [q,Onset.Skew.blend])
  obtain ⟨s,_,_,k⟩ := solenoidal_flow (d:=d) 1
  simp only [one_smul] at s k
  have a : (fun z => ⟪e,Y.current z⟫) =ᵐ[volume] 0 := by
    filter_upwards [(ae_restrict_iff' (measurable_rim (d:=d) 1)).mp l] with x f
    rcases (Mollifier.range d.width (expand Λ (outsideRegion v)) x).1.eq_or_lt
      with p | p
    · change ⟪e,(J.state w Λ (S (w/Λ))).current x⟫ = (0:ℝ)
      rw [k x p.symm,inner_zero_right]
    exact f ⟨p,(Mollifier.range d.width _ x).2⟩
  have j : ⟪e,Y.current z⟫ = 0 :=
    congrFun (Measure.eq_of_ae_eq a (continuous_const.inner s.continuous) continuous_zero) z
  unfold e at j
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at j
  exact mul_ne_zero (inv_ne_zero u) (pow_ne_zero _ u) j

theorem total_floor (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) :
    ∃ m > (0:ℝ), ∀ {α : Fin 6 → ℝ} {K : ℝ} (r : Physical d L hi α K),
      ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), m*(1+s+t)^2 ≤ totalPrice (coefficient r s t) := by
  obtain ⟨e,n,o⟩ := some_polarization d
  obtain ⟨q,u,g⟩ := weighted_floor r₀ p zero_lt_one
  let z := ‖rateRead d (Sensor.rim v w Λ 1) e‖
  have l : 0 < z := norm_pos_iff.mpr o
  refine ⟨q*(min 1 z)^2,by positivity,?_⟩
  intro α K r s i t j
  rw [coefficient,baseline_unique r₀ r]
  refine le_trans ?_ ((g e n s i t j).trans
    (oriented_cheaper _ e r₀ n s t))
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) u.le
  calc
    _ = min 1 z + (s+t)*min 1 z := by ring
    _ ≤ _ := add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (add_nonneg i j))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
