/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionGain

/-! # Uniform law for electric plus magnetic self-energy -/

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

/-- Self-field energy in joules, omitting the prescribed coil field. -/
def selfEnergy (r : Physical d L hi α K) (t : ℝ) :=
  selfJoules r t + totalJoules r t

theorem selfEnergy_launch (r : Physical d L hi α K) :
    selfEnergy r 0 = selfJoules r 0 := by
  rw [selfEnergy,totalJoules_eq r (by norm_num),
    show actual r 0 = field v d.width d.length by simp [actual,forced,interaction,free_zero],
    launch_magnetic d]
  simp

def selfLoss (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) :=
  pressureUnit * SI.light^3 * Moment.retainedLoss d A

theorem selfLoss_eq (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) :
    selfLoss d A = magneticLoss d A - electricGain d A := by
  rw [selfLoss,magneticLoss,electricGain,Moment.retainedLoss]
  ring

theorem selfLoss_cont (d : Loaded b W S w Λ) : Continuous (selfLoss d) :=
  continuous_const.mul (Moment.retainedLoss_cont d)

theorem selfLoss_bounds (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) :
    0 ≤ selfLoss d A ∧
    (selfLoss d A = 0 ↔ (A 0 = 0 ∧ A 2 = 0) ∨ (A 0 = ⊤ ∧ A 2 = ⊤)) := by
  have p : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  obtain ⟨q,k⟩ := Moment.retainedLoss_bounds d A
  exact ⟨mul_nonneg p.le q,by rw [selfLoss,mul_eq_zero,or_iff_right p.ne',k]⟩

theorem selfEnergy_law (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      |selfEnergy r 0 - selfEnergy r t - selfLoss d (realTime α t) * t^2| ≤ η*t^2 := by
  obtain ⟨c,i,k⟩ := self_law r₀ m (half_pos p)
  obtain ⟨B,u,f⟩ := gain_estimate d m hi
  refine ⟨min c (η/2/B),⟨lt_min i.1 (by positivity),(min_le_left ..).trans i.2⟩,?_⟩
  intro α h K r t a
  have j := a.2.trans (min_le_left ..)
  have s : t ∈ Icc (0:ℝ) 10 := ⟨a.1.le,j.trans (i.2.trans (by norm_num))⟩
  have z : B*t^3 ≤ η/2*t^2 := by
    rw [show B*t^3 = (t*B)*t^2 by ring]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ u).mp (a.2.trans (min_le_right ..))) (sq_nonneg _)
  rw [selfEnergy_launch,selfEnergy,selfLoss_eq,sub_mul,show ∀ x y z u v : ℝ,
    x - (y+z) - (u-v) = (x-y-u) - (z-v) from by intros; ring]
  exact (abs_sub ..).trans ((add_le_add (k α h r t ⟨a.1,j⟩) ((f α h r t s).trans z)).trans_eq
    (by rw [← add_mul,add_halves]))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
