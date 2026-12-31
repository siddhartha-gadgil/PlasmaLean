/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetWindows

/-! # Relative error on all windows containing a common cold rim -/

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

theorem probe_split {A : Set Space} (h : MeasurableSet A) (k : A ⊆ D)
    (X : MaxwellGroup.State) :
    ‖Sensor.probe D e X‖^2 =
      ‖Sensor.probe A e X‖^2 + ‖Sensor.probe (D \ A) e X‖^2 := by
  have i : IntegrableOn (fun z => ⟪e,readE (X z)⟫^2) D := by
    refine (Lp.memLp (Sensor.probe D e X)).integrable_sq.congr ?_
    filter_upwards [probe_ae D e X] with z j
    rw [j]
  rw [probe_integral,probe_integral,probe_integral,setIntegral_sdiff h i k]
  ring

theorem probe_combine {A : Set Space} (h : MeasurableSet A) (k : A ⊆ D)
    (p : 0 ≤ η) {X Y : MaxwellGroup.State}
    (a : ‖Sensor.probe A e X‖ ≤ η * ‖Sensor.probe A e Y‖)
    (b : ‖Sensor.probe (D \ A) e X‖ ≤ η * ‖Sensor.probe (D \ A) e Y‖) :
    ‖Sensor.probe D e X‖ ≤ η * ‖Sensor.probe D e Y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg p (norm_nonneg _))
  rw [probe_split D e h k,mul_pow,probe_split D e h k,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) a 2)
    (pow_le_pow_left₀ (norm_nonneg _) b 2)

/-- A single small-exposure scale works for the two response currents,
all masks containing a prescribed rim, and all directions. -/
theorem precise_common (d : Loaded b W S w Λ) (p : 0 < η) (h : 0 < δ) :
    ∃ c > (0:ℝ), ∀ D : Set Space, MeasurableSet D → Sensor.rim v w Λ δ ⊆ D →
      Precise d D η c := by
  let ζ := min δ 1
  let A := Sensor.rim v w Λ ζ
  have g : MeasurableSet A := measurable_rim (d:=d) ζ
  have o : A ⊆ Sensor.rim v w Λ δ :=
    fun _ i => ⟨i.1,i.2.trans (min_le_left ..)⟩
  obtain ⟨a,q,u⟩ := precise_fixed A d p
  obtain ⟨b,r,v⟩ := Interior.signal d (δ:=ζ) ⟨lt_min h one_pos,min_le_right ..⟩ (half_pos p)
  refine ⟨min a b,lt_min q r,?_⟩
  intro D m j i k s l e
  apply probe_combine D e g (o.trans j) p.le (u i k s (Ioc_subset_Ioc_right (min_le_left ..) l) e)
  apply Interior.average_bound d i _ e l.1
  intro t y
  apply Interior.project_bound _ e (half_pos p).le (m.diff g)
  filter_upwards [v i k t (Ioc_subset_Ioc_right (l.2.trans (min_le_right ..)) y)]
    with z w n
  exact w n.2 e

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
