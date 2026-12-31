/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetForecastCalibration

/-! # Brightness compensates for unbounded active scattering -/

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

theorem profile_budget (r : Physical d L hi α K) (p : 0 < t) (h : ∀ i, 0 ≤ α i)
    (g : Visible (entry d) P) (q : ‖P‖ ≤ 1)
    (k : ‖fullJet r α t‖ ≤ C) :
    brightness d P * min 1 ((α 0+α 2)*t) ≤ t*(‖P (forecast r t)‖+2*C) := by
  let V := Relaxation.profile d.profile.data (α 0*t) (α 2*t)
  have v := profile_lower d g (mul_nonneg (h 0) p.le) (mul_nonneg (h 2) p.le)
  have w := (Relaxation.contraction q _).trans k
  have z : ‖P V‖ ≤ t*(‖t⁻¹ • P V + P (fullJet r α t)‖ + C) := by
    have a := (norm_sub_le (t⁻¹ • P V + P (fullJet r α t)) (P (fullJet r α t))).trans
      (add_le_add le_rfl w)
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le] at a
    exact (inv_mul_le_iff₀ p).mp a
  rw [forecast_eq r p,map_smul,map_add,map_smul,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num,
    add_mul (α 0)]
  exact (show _ = 2 * (brightness d P/2 * min 1 (α 0*t + α 2*t)) by ring).trans_le
    ((mul_le_mul_of_nonneg_left (v.trans z) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold V; ring))

/-- A threshold for the forecast in its natural normalized field units.
Its width depends on the two calibration readings alone. -/
theorem exposed (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (u : σ ∈ Ioc (0:ℝ) 1) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K),
      ∀ (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G],
      ∀ (P : MaxwellGroup.State →L[ℝ] G), Visible (entry d) P → ‖P‖ ≤ 1 →
      ∀ t ∈ Ioc (0:ℝ) (c*brightness d P),
      σ ≤ (1+α 0+α 2)*t → 1 ≤ ‖P (forecast r t)‖ := by
  obtain ⟨B,j,k⟩ := orbit_bounded r₀ m
  let c := σ/2 / (1+2*B)
  have p := u.1
  have a : 0 < c := by unfold c; positivity
  have v : c ≤ σ/2 := div_le_self (by positivity) (by linarith)
  refine ⟨c,⟨a,v.trans ((half_lt_self p).le.trans u.2)⟩,?_⟩
  intro α h K r G _ _ P g q t w i
  have z : t ≤ σ/2 := w.2.trans ((mul_le_of_le_one_right a.le (brightness_le d P)).trans v)
  have y : σ/2 ≤ min 1 ((α 0 + α 2)*t) :=
    le_min ((half_lt_self p).le.trans u.2) (by linarith only [i,z])
  have k₁ : ‖fullJet r α t‖ ≤ B := k _
  have l := profile_budget r w.1 h g q k₁
  have b := ((mul_le_mul_of_nonneg_left y (brightness_pos d g).le).trans l)
  have e : t*(1+2*B) ≤ brightness d P*(σ/2) := by
    refine (mul_le_mul_of_nonneg_right w.2 (by positivity)).trans_eq ?_
    unfold c
    field_simp
  exact le_of_add_le_add_right ((mul_le_mul_iff_right₀ w.1).mp (e.trans b))

end Forecast

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
