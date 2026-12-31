/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastStart

/-! # One nonzero forecast for both slow and fast active scattering -/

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

def window (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (D : Set Space) (e : Space) :=
  max (1+α 0+α 2)⁻¹ (brightness d (Sensor.probe D e))

theorem window_bounds (d : Loaded b W S w Λ) (h : ∀ i, 0 ≤ α i) :
    window d α D e ∈ Ioc (0:ℝ) 1 := by
  have p : 1 ≤ 1+α 0+α 2 :=
    (le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))
  exact ⟨lt_max_of_lt_left (inv_pos.mpr (zero_lt_one.trans_le p)),
    max_le (inv_le_one_of_one_le₀ p) (brightness_le d _)⟩

theorem signal (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ) :
    ∃ m ∈ Ioc (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K),
      (∀ t ∈ Ioc (0:ℝ) c, m ≤ ‖forecast r t‖) ∧
      ∀ B : Set Space, MeasurableSet B → Sensor.rim v w Λ δ ⊆ B →
      ∀ e : Space, ‖e‖ = 1 → ∀ t ∈ Ioc (0:ℝ) (c * window d α B e),
        m ≤ ‖Sensor.probe B e (forecast r t)‖ := by
  obtain ⟨m,u,s,v,k⟩ := start r₀ p q
  obtain ⟨w,h,g⟩ := exposed r₀ p v
  let I := ContinuousLinearMap.id ℝ MaxwellGroup.State
  have y : 0 < brightness d I := brightness_pos d (entry_visible d)
  let c := min s (w * brightness d I)
  have j : 0 < c := lt_min v.1 (mul_pos h.1 y)
  have l : c ≤ w := (min_le_right ..).trans (mul_le_of_le_one_right h.1.le (brightness_le ..))
  refine ⟨m,u,c,⟨j,l.trans h.2⟩,?_⟩
  intro α a K r
  constructor
  · intro t i
    rcases le_total ((1+α 0+α 2)*t) s with b|b
    · exact (k α a r t i.1 b).1
    exact u.2.trans (g α a r _ I (entry_visible d) ContinuousLinearMap.norm_id_le
      t ⟨i.1,i.2.trans (min_le_right ..)⟩ b)
  intro B o b e n t i
  have z := i.2
  rw [window,mul_max_of_nonneg _ _ j.le,le_max_iff] at z
  rcases z with z|z
  · have x : 0 < 1+α 0+α 2 := by linarith [a 0,a 2]
    have f := (le_div_iff₀ x).mp (show t ≤ c/(1+α 0+α 2) from by rw [div_eq_mul_inv]; exact z)
    exact (k α a r t i.1 ((mul_comm ..).trans_le (f.trans (min_le_left ..)))).2 B o b e n
  rcases le_total ((1+α 0+α 2)*t) s with d₁|d₁
  · exact (k α a r t i.1 d₁).2 B o b e n
  have x := pos_of_mul_pos_right (i.1.trans_le z) j.le
  exact u.2.trans (g α a r _ _ (visible_probe ((brightness_visible B e d).mp x))
    (probe_cap B n) t ⟨i.1,z.trans (mul_le_mul_of_nonneg_right l x.le)⟩ d₁)

end Forecast

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
