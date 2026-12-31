/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionEnergy

/-! # Uniform launch law for the measured magnetic self-energy -/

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

def magneticLoss (d : Loaded b W S w Λ) (A : Fin 6 → ℝ≥0∞) :=
  pressureUnit * SI.light^3 * Moment.crossLoss d A

theorem self_law (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      |selfJoules r 0 - selfJoules r t - magneticLoss d (realTime α t) * t^2| ≤ η*t^2 := by
  let P := pressureUnit * SI.light^3
  let T := ε * SI.light^2 / 2
  have p₀ : 0 < P := by norm_num [P,pressureUnit,Fusion.keV,SI.light]
  have p₁ : 0 < T := by have := permittivity d; have := light_pos; unfold T; positivity
  obtain ⟨c,i,k⟩ := magnetic_law r₀ m (div_pos (half_pos p) p₀)
  obtain ⟨R,u,w⟩ := physical_quadratic d m hi
  refine ⟨min c (η/2/(T*R)),⟨lt_min i.1 (by positivity),(min_le_left ..).trans i.2⟩,?_⟩
  intro α h K r t a
  have j := a.2.trans (min_le_left ..)
  have s : t ∈ Ioc (0:ℝ) 10 := ⟨a.1,j.trans (i.2.trans (by norm_num))⟩
  have z := (w α h r t (Ioc_subset_Icc_self s)).2.2
  let I := ∫ y, ‖r.system.B t y - r.system.B 0 y‖^2
  have z₀ : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have z₁ : I ≤ R*t^4 := (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans z
  have e : T*I ≤ η/2*t^2 := calc
    _ ≤ T * (R*t^4) := mul_le_mul_of_nonneg_left z₁ p₁.le
    _ = (t^2 * (T*R)) * t^2 := by ring
    _ ≤ η/2*t^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (le_div_iff₀ (mul_pos p₁ u)).mp
      exact (show t^2 ≤ t by rw [sq]; exact mul_le_of_le_one_right a.1.le (j.trans i.2)).trans
        (a.2.trans (min_le_right ..))
  have v := mul_le_mul_of_nonneg_left (k α h r t ⟨a.1,j⟩) p₀.le
  rw [mul_div_cancel₀ _ p₀.ne'] at v
  rw [self_balance r s,magneticLoss,sub_right_comm,← sub_mul,← mul_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg p₀.le,abs_of_nonneg (sq_nonneg t),
    abs_of_nonneg (mul_nonneg p₁.le z₀)]
  exact (add_le_add (mul_le_mul_of_nonneg_right v (sq_nonneg _)) e).trans_eq
    (by rw [← add_mul,add_halves])

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
