/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimThreshold

/-! # The active clock for a strong projected reading without a prescribed rim -/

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


theorem wavePair_bright_upper (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ D : Set Space, MeasurableSet D →
    ∀ e : Space, ‖e‖ = 1 → M ≤ amplitude r D e →
    ∀ z T : ℝ, T ≤ 10 →
    Tracks (polarized r D e) (fun t => z * Sensor.price D e (wavePair r t)) η T →
      T ≤ C/(1+α 0+α 2) := by
  obtain ⟨m,q,a⟩ := projected_rate r₀
  obtain ⟨B,k,l⟩ := regular_bound d p hi
  obtain ⟨b,h,y⟩ := wavePair_spread r₀ p
  have v := fractionFit_pos j
  let M := max (2*b) (max (4*B/(fractionFit η/2)) (‖baseline r₀‖+1))
  have pm : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨M,pm,10+8/(m*(fractionFit η/2)),by positivity,?_⟩
  intro α h K r D g e n w z T t u
  have i := add_nonneg (h 0) (h 2)
  rw [add_assoc]
  rcases le_or_gt T 0 with x|x
  · exact x.trans (by positivity)
  refine bright_arithmetic q (half_pos v) i (norm_nonneg _) x t ((le_max_right ..).trans w)
    (a α h r D e n) ?_
  have o := wavePair_fit_floor D e r p h g j (pm.trans_le w) t u ⟨x,le_rfl⟩
  have c : 2*b ≤ amplitude r D e := (le_max_left ..).trans w
  have j : amplitude r D e/2 ≤ ‖Sensor.probe D e (wavePair r T)‖ :=
    by linarith only [c,(abs_le.mp (y r D e n T)).1]
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ o) x.le).trans
    (projected_ceiling D e r n h x (l α h r T ⟨x,t⟩))
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left j v.le

theorem wavePair_bright_lower (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∃ ν > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ {K} (r : Physical d L hi α K),
    ∀ D : Set Space, MeasurableSet D → ∀ e : Space, ‖e‖ = 1 → M ≤ amplitude r D e →
    ∀ l > (0:ℝ), Precise d D ν l →
      Tracks (polarized r D e) (fun t => Sensor.price D e (wavePair r t)) η
        (min c l / (1+α 0+α 2)) := by
  obtain ⟨b,h,y⟩ := wavePair_spread r₀ p
  obtain ⟨u,g,x⟩ := tracking_threshold j
  obtain ⟨B,hB,bd⟩ := transition_bounded r₀ p
  obtain ⟨z,hz,v⟩ := tolerance zero_lt_one hB.le g
  obtain ⟨c,i,k⟩ := transition_law r₀ p hz
  refine ⟨b+1,by positivity,z,hz,c,i,?_⟩
  intro α f K r D m e n w l _ q t a
  have u : 1 ≤ 1+α 0+α 2 := (le_add_of_nonneg_right (f 0)).trans (le_add_of_nonneg_right (f 2))
  have s := (mul_comm _ _).trans_le ((le_div_iff₀ (zero_lt_one.trans_le u)).mp a.2)
  have j : t ∈ Icc (0:ℝ) 10 := ⟨a.1.le,(le_mul_of_one_le_left a.1.le u).trans
    (s.trans ((min_le_left ..).trans (i.2.trans (by norm_num))))⟩
  have g := k α f r t a.1 (s.trans (min_le_left ..))
  have o := bd (α 1*t) (α 4*t)
  rw [← transition_fixed r₀ r] at g o
  have a₁ : 1 ≤ ‖Sensor.probe D e (wavePair r t)‖ :=
    by linarith only [w,(abs_le.mp (y r D e n t)).1]
  exact x ‖Sensor.probe D e (signature r t)‖ ‖Sensor.probe D e (wavePair r t)‖ _ _ t
    (norm_nonneg _) (norm_nonneg _) a.1
    (by rw [(normalized_energy D e r m j).1,Sensor.price]; ring)
    rfl ((abs_norm_sub_norm_le ..).trans ((pair_error D e r hz.le a.1 f g o n q
      (s.trans (min_le_right ..))).trans (v _ a₁)))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
