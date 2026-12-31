/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionFloor

/-! # Uniformly small normalized errors in complementary electromagnetic readings -/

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


open Spectral.Full (realTime)
open Onset.Relaxation

def forecast (r : Physical d L hi α K) (t : ℝ) :=
  (-2:ℝ) • ((t^2)⁻¹ • electricTerm r α t)

def inducedRead (r : Physical d L hi α K) (t : ℝ) :=
  divided r t - Onset.project (divided r t)

theorem forecast_eq (r : Physical d L hi α K) (p : 0 < t) :
    forecast r t = (-2:ℝ) • (t⁻¹ • Relaxation.profile d.profile.data (α 0*t) (α 2*t) +
      fullJet r α t) := by
  rw [forecast,electricTerm,transient,smul_add,inv_smul_smul₀ (pow_ne_zero 2 p.ne'),
    smul_smul,cubeJet_real,show (t^2)⁻¹*t = t⁻¹ by field_simp]

theorem net_gap (r : Physical d L hi α K) (b₀ : ∀ i, 0 ≤ α i) (h : b.Q ≤ L)
    (p : 0 < t)
    (g : ‖actual r t - field v d.width d.length -
      (transient d α t + t^2 • secondJet r (realTime α t))‖ ≤ η/2*t^2) :
    ‖signature r t - forecast r t‖ ≤ η ∧
      ‖inducedRead r t - Moment.induction d.profile.data (realTime α t)‖ ≤ η := by
  let X := (t^2)⁻¹ • electricTerm r α t
  let Y := Moment.induction d.profile.data (realTime α t)
  have ix : Onset.project X = X := by unfold X; rw [map_smul,electric_pure r h b₀ p.le]
  have iy : Onset.project Y = 0 := Moment.induction_magnetic ..
  have z : ‖divided r t - (X+Y)‖ ≤ η/2 := by
    have a := mul_le_mul_of_nonneg_left g (norm_nonneg ((t^2)⁻¹))
    rw [← norm_smul,smul_sub,secondJet,smul_add (t^2),
      ← add_assoc,smul_add,inv_smul_smul₀ (pow_ne_zero 2 p.ne'),
      Real.norm_of_nonneg (by positivity),mul_left_comm,inv_mul_cancel₀ (pow_ne_zero 2 p.ne'),
      mul_one] at a
    exact a
  have w := (Relaxation.contraction electric_projection _).trans z
  rw [map_sub,map_add,ix,iy,add_zero] at w
  constructor
  · rw [signature,show normalizedChange r t = (-2:ℝ) • divided r t from rfl,map_smul,
      forecast,← smul_sub,norm_smul,show ‖(-2:ℝ)‖=2 by norm_num]
    exact (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have k := (norm_sub_le ..).trans (add_le_add z w)
  rw [add_halves] at k
  refine le_trans ?_ k
  unfold inducedRead
  exact le_of_eq (congrArg norm (show divided r t - Onset.project (divided r t) - Y =
    divided r t - (X+Y) - (Onset.project (divided r t) - X) by abel))

theorem net (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      ‖signature r t - forecast r t‖ ≤ η ∧
      ‖inducedRead r t - Moment.induction d.profile.data (realTime α t)‖ ≤ η := by
  obtain ⟨c,i,k⟩ := two_term r₀ m (half_pos p)
  refine ⟨c,i,?_⟩
  intro α h K r t q
  exact net_gap r h m q.1 (k α h r t q)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
