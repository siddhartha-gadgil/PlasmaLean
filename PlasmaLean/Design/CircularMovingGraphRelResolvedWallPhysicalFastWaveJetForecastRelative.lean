/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastFloor

/-! # A rate-independent electric prediction and a directional interval -/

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
open Forecast (window_bounds)

theorem forecast_relative (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (q : 0 < δ) (h : 0 < η) :
    ∃ m > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K),
      (∀ t ∈ Ioc (0:ℝ) c,
        m ≤ ‖forecast r t‖ ∧ ‖signature r t - forecast r t‖ ≤ η * ‖forecast r t‖) ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 → ∀ t ∈ Ioc (0:ℝ) (c * Forecast.window d α B e),
        let P := Sensor.probe B e
        m ≤ ‖P (forecast r t)‖ ∧ ‖P (signature r t) - P (forecast r t)‖ ≤ η * ‖P (forecast r t)‖ := by
  obtain ⟨m,u,s,j,w⟩ := Forecast.signal r₀ p q
  obtain ⟨c,i,k⟩ := net r₀ p (mul_pos h u.1)
  refine ⟨m,u.1,min c s,⟨lt_min i.1 j.1,(min_le_left ..).trans i.2⟩,?_⟩
  intro α a K r
  obtain ⟨y,v⟩ := w α a r
  constructor
  · intro t g
    have l := y t (Ioc_subset_Ioc_right (min_le_right ..) g)
    exact ⟨l,(k α a r t (Ioc_subset_Ioc_right (min_le_left ..) g)).1.trans
      (mul_le_mul_of_nonneg_left l h.le)⟩
  intro B b₁ b₂ e n t g P
  have z := window_bounds B e d a
  have l := v B b₁ b₂ e n t (Ioc_subset_Ioc_right
    (mul_le_mul_of_nonneg_right (min_le_right ..) z.1.le) g)
  have b : t ≤ c := g.2.trans ((mul_le_of_le_one_right (le_min i.1.le j.1.le) z.2).trans
    (min_le_left ..))
  refine ⟨l,?_⟩
  rw [← map_sub]
  exact (Relaxation.contraction (probe_cap B n) _).trans
    ((k α a r t ⟨g.1,b⟩).1.trans (mul_le_mul_of_nonneg_left l h.le))

/-- An arbitrary observation aperture also admits the common time
interval wherever the forecasted normalized signal exceeds a fixed
threshold. This criterion uses only the prescribed launch. -/
theorem forecast_threshold (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (m : 0 < σ) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ B : Set Space, MeasurableSet B →
    ∀ e : Space, ‖e‖ = 1 → ∀ t ∈ Ioc (0:ℝ) c,
      σ ≤ ‖Sensor.probe B e (forecast r t)‖ →
      let H := Sensor.price B e (forecast r t)
      |polarized r B e t - H * t^4| ≤ η * (H * t^4) := by
  obtain ⟨u,g,y⟩ := tracking_threshold j
  obtain ⟨c,i,k⟩ := net r₀ p (mul_pos g m)
  refine ⟨c,i,?_⟩
  intro α a K r B b e n t h l H
  have z : t ∈ Icc (0:ℝ) 10 := ⟨h.1.le,h.2.trans (i.2.trans (by norm_num))⟩
  refine y ‖Sensor.probe B e (signature r t)‖ ‖Sensor.probe B e (forecast r t)‖ _ _ t
    (norm_nonneg _) (norm_nonneg _) h.1
    (by rw [(normalized_energy B e r b z).1,Sensor.price]; ring) rfl ?_
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [← map_sub]
  exact (Relaxation.contraction (probe_cap B n) _).trans
    ((k α a r t h).1.trans (mul_le_mul_of_nonneg_left l g.le))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
