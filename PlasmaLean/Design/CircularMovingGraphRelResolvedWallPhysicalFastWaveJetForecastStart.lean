/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastLift

/-! # Lower bound on the corrected signal before the active exposure threshold -/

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

omit [InnerProductSpace ℝ G] in
theorem carry {m : ℝ} {X Y Z : G} (h : m ≤ ‖X‖)
    (s : ‖Y-X‖ ≤ 1/2 * ‖X‖) (t : ‖Y-Z‖ ≤ m/4) : m/4 ≤ ‖Z‖ := by
  linarith only [h,s,t,(abs_le.mp (abs_norm_sub_norm_le Y X)).1,
    (abs_le.mp (abs_norm_sub_norm_le Y Z)).2]

theorem start (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ) :
    ∃ m ∈ Ioc (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K) (t : ℝ), 0 < t →
      (1+α 0+α 2)*t ≤ c →
      m ≤ ‖forecast r t‖ ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 → m ≤ ‖Sensor.probe B e (forecast r t)‖ := by
  obtain ⟨m,u,g⟩ := wavePair_norm r₀ p q
  obtain ⟨c,i,k⟩ := wavePair_relative r₀ p q (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨b,l,y⟩ := net r₀ p (show 0 < m/4 by positivity)
  refine ⟨min 1 (m/4),⟨lt_min zero_lt_one (by positivity),min_le_left ..⟩,
    min c b,⟨lt_min i.1 l.1,(min_le_left ..).trans i.2⟩,?_⟩
  intro α h K r t j v
  have x : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))
  obtain ⟨_,_,z,w⟩ := k α h r t
    ⟨j,(le_div_iff₀ (zero_lt_one.trans_le x)).mpr
      ((mul_comm ..).trans_le (v.trans (min_le_left ..)))⟩
  have n := (y α h r t ⟨j,(le_mul_of_one_le_left j.le x).trans
    (v.trans (min_le_right ..))⟩).1
  obtain ⟨j₁,j₂⟩ := g α h r t
  refine ⟨(min_le_right ..).trans
    (carry ((le_mul_of_one_le_right u.le x).trans j₁) z n),?_⟩
  intro D a b e l
  refine (min_le_right ..).trans (carry (j₂ D b e l) (w D a b e l) ?_)
  rw [← map_sub]
  exact (Relaxation.contraction (probe_cap D l) _).trans n

end Forecast

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
