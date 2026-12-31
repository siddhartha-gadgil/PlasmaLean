/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightError

/-! # A matching lower duration for measurements with large quartic coefficient -/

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


theorem bright_lower (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L)
    (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∃ ν > (0:ℝ),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ {K} (r : Physical d L hi α K),
    ∀ D : Set Space, MeasurableSet D → ∀ e : Space, ‖e‖ = 1 → M ≤ amplitude r D e →
    ∀ c ∈ Ioc (0:ℝ) 1, Precise d D ν c →
      Tritium.Fits (polarized r D e) (Sensor.price D e (coefficient r (α 0) (α 2))) η
        (c / (1+α 0+α 2)) := by
  have z : 0 < pressureUnit * SI.light^3 / 8 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  obtain ⟨u,q,k⟩ := relative_transfer z j.1 j.2
  obtain ⟨N,f,l⟩ := regular_bound d p hi
  let B := N + ‖jet r₀ 0 0‖
  have b : 0 < B := add_pos_of_pos_of_nonneg f (norm_nonneg _)
  refine ⟨max (4*B/u) ‖baseline r₀‖,lt_max_of_lt_left (by positivity),
    u/8,by positivity,?_⟩
  intro α h K r D m e n v c i g t w
  let U := coefficient r₀ (α 0) (α 2)
  let A := ‖Sensor.probe D e U‖
  have eq : coefficient r (α 0) (α 2) = U := by
    rw [coefficient,baseline_unique r₀ r]
    rfl
  rw [amplitude,eq] at v
  have y : 0 < A := lt_of_lt_of_le (lt_max_of_lt_left (by positivity)) v
  have j : 1 ≤ 1+α 0+α 2 :=
    (le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))
  have e₁ : (1+α 0+α 2)*t ≤ c := (mul_comm _ _).trans_le
    ((le_div_iff₀ (zero_lt_one.trans_le j)).mp w.2)
  have e₂ : t ∈ Ioc (0:ℝ) 10 := ⟨w.1,(le_mul_of_one_le_left w.1.le j).trans
    (e₁.trans (i.2.trans (by norm_num)))⟩
  have b₁ := (norm_sub_le _ (jet r₀ 0 0)).trans (add_le_add (l α h r t e₂) le_rfl)
  have o := comparison_active D e r₀ r (by positivity) w.1 h b₁ n g e₁
  obtain ⟨x,v⟩ := max_le_iff.mp v
  have y₁ := (div_le_iff₀ q).mp x
  have y₂ := mul_le_mul_of_nonneg_left v q.le
  rw [eq]
  refine k A y ‖Sensor.probe D e (signature r t)‖ A _ _ t (norm_nonneg _) (norm_nonneg _)
    w.1 ?_ rfl ?_ (o.trans ?_)
  · rw [(normalized_energy D e r m (Ioc_subset_Icc_self e₂)).1,Sensor.price]
    ring
  · rw [Sensor.price]
    unfold A
    exact le_of_eq (by ring)
  change 2 * (B + u/8*(‖baseline r₀‖ + A)) ≤ u*A
  change 4*B ≤ A*u at y₁
  change u*‖baseline r₀‖ ≤ u*A at y₂
  linarith only [y₁,y₂]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
