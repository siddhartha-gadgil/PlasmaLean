/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastRelative

/-! # Uniform relative prediction of the measured SI electric energies -/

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


/-- The signal uses only the launch, rates and observation time. -/
theorem forecast_fixed (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) (p : 0 < t) :
    forecast r t = (-2:ℝ) • (t⁻¹ • Relaxation.profile d.profile.data (α 0*t) (α 2*t) +
      cubeJet r₀ (Spectral.Full.realTime α t)) := by
  rw [forecast_eq r p,← cubeJet_real,cubeJet_fixed r₀ r]

/-- One time interval works for all six nonnegative rates for total
energy. For each directional reading the guaranteed width is at least
the larger of the inverse active rate and the calibration brightness,
multiplied by the same fixed constant. -/
theorem forecast_law (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
      Tracks (totalJoules r) (fun t => totalPrice (forecast r t)) η c ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 →
      Tracks (polarized r B e) (fun t => Sensor.price B e (forecast r t)) η
        (c * Forecast.window d α B e) := by
  obtain ⟨u,g,y⟩ := tracking_threshold j
  obtain ⟨_,_,c,i,f⟩ := forecast_relative r₀ p q g
  refine ⟨c,i,?_⟩
  intro α z K r
  obtain ⟨b₁,b₂⟩ := f α z r
  constructor
  · intro t h
    have v : t ∈ Icc (0:ℝ) 10 := ⟨h.1.le,h.2.trans (i.2.trans (by norm_num))⟩
    exact y ‖signature r t‖ ‖forecast r t‖ _ _ t (norm_nonneg _) (norm_nonneg _) h.1
      (by rw [(normalized_energy _ 0 r MeasurableSet.univ v).2,totalPrice]; ring)
      rfl ((abs_norm_sub_norm_le ..).trans (b₁ t h).2)
  intro B m l e n t h
  have v : t ∈ Icc (0:ℝ) 10 := ⟨h.1.le,h.2.trans ((mul_le_of_le_one_right i.1.le
    (Forecast.window_bounds B e d z).2).trans (i.2.trans (by norm_num)))⟩
  exact y ‖Sensor.probe B e (signature r t)‖ ‖Sensor.probe B e (forecast r t)‖ _ _ t
    (norm_nonneg _) (norm_nonneg _) h.1
    (by rw [(normalized_energy B e r m v).1,Sensor.price]; ring)
    rfl ((abs_norm_sub_norm_le ..).trans (b₂ B m l e n t h).2)

theorem forecast_visible (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (j : η ∈ Ioo (0:ℝ) 1)
    (m : MeasurableSet D) (l : Sensor.rim v w Λ δ ⊆ D) (n : ‖e‖ = 1)
    (k : Sensor.probe D e (entry d) ≠ 0) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K),
      Tracks (polarized r D e) (fun t => Sensor.price D e (forecast r t)) η c := by
  obtain ⟨c,i,f⟩ := forecast_law r₀ p q j
  refine ⟨c * Forecast.brightness d (Sensor.probe D e),⟨mul_pos i.1
    ((Forecast.brightness_visible D e d).mpr k),
    (mul_le_of_le_one_right i.1.le (Forecast.brightness_le d _)).trans i.2⟩,?_⟩
  intro α a K r t u
  exact (f α a r).2 D m l e n t
    ⟨u.1,u.2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) i.1.le)⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
