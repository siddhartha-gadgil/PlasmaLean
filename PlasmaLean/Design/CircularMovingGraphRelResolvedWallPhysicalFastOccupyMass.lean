/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyRead

/-! # Transverse thermal occupation in shrinking physical patches -/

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

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

/-- One fixed momentum band and one rate threshold suffice for every thermal
observation on the interior time slab, uniformly over measurable spatial patches
of volume at least εη² and arbitrary measurable time subsets. -/
theorem intervals (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W)
    (i : Fin 4) (n : Space) (hn : n ≠ 0) :
    ∃ B : Set Space, MeasurableSet B ∧ Bornology.IsBounded B ∧
    ∃ κ > (0:ℝ), (∀ p ∈ B, κ ≤ ‖p‖ ∧ κ ≤ |⟪p,n⟫|) ∧
    ∀ ε > (0:ℝ), ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ {D A : Set Space},
      Cuts.Regular D → MeasurableSet A → A ⊆ D →
      Inventory.window A ⊆ (expand Λ W)ᶜ ∩ scaledOuter v.v Λ →
      ε * η^2 ≤ volume.real A → ∀ T : Set ℝ, MeasurableSet T → T ⊆ Icc (1:ℝ) 10 →
      volume.real T * ((10:ℝ)^20 * 0.0003) * volume.real A ≤
        (occupied D r.system i 0 10).real {s | s.1 ∈ T ∧ s.2.1 ∈ A ∧ s.2.2 ∈ B} := by
  obtain ⟨B,m,z,κ,k,w,l⟩ := kinetic c₀ h cover f mw i n hn
  refine ⟨B,m,z,κ,k,w,?_⟩
  intro ε pe
  have p := light_pos
  obtain ⟨H,pH,q⟩ := l (ε / SI.light^3) (by positivity)
  refine ⟨H,pH,?_⟩
  intro η e α a v K r D A o u ad cl vol T mt sub
  have fv : volume (Inventory.window A) ≠ ⊤ :=
    ne_top_of_le_ne_top (Inventory.window_finite o) (measure_mono (image_mono ad))
  have scale : ε / SI.light^3 * η^2 ≤ volume.real (Inventory.window A) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (SI.light^3),← window_volume]
    exact vol
  have obs := q _ e α a v r (window_meas u) fv cl scale
  obtain ⟨int,eq⟩ := read r o i u m ad mt (sub.trans (Icc_subset_Ioc zero_lt_one le_rfl))
  rw [eq,mul_assoc,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae (integrableOn_const ((measure_mono sub).trans_lt measure_Icc_lt_top).ne) int
  filter_upwards [ae_restrict_mem mt] with t ht
  change (10:ℝ)^20 * 0.0003 * volume.real A ≤ normalized r i A B t
  rw [window_volume,normalized]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (obs t (sub ht)) (by positivity))
  exact le_of_eq (by ring)

/-- In particular, the actual time-integrated occupation on [1,10] is bounded
below by a fixed positive multiple of the SI volume. -/
theorem mass (c₀ : Charged.Controlled d L hi) (h : Chamber d L hi)
    (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W)
    (i : Fin 4) (n : Space) (hn : n ≠ 0) :
    ∃ B : Set Space, MeasurableSet B ∧ Bornology.IsBounded B ∧
    ∃ κ > (0:ℝ), (∀ p ∈ B, κ ≤ ‖p‖ ∧ κ ≤ |⟪p,n⟫|) ∧
    ∃ c > (0:ℝ), ∀ ε > (0:ℝ), ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H/η^2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ {D A : Set Space},
      Cuts.Regular D → MeasurableSet A → A ⊆ D →
      Inventory.window A ⊆ (expand Λ W)ᶜ ∩ scaledOuter v.v Λ →
      ε * η^2 ≤ volume.real A →
      c * volume.real A ≤
        (occupied D r.system i 0 10).real {s | s.1 ∈ Icc (1:ℝ) 10 ∧ s.2.1 ∈ A ∧ s.2.2 ∈ B} := by
  obtain ⟨B,m,z,κ,k,w,l⟩ := intervals c₀ h cover f mw i n hn
  refine ⟨B,m,z,κ,k,w,volume.real (Icc (1:ℝ) 10) * ((10:ℝ)^20 * 0.0003),?_,?_⟩
  · norm_num [Measure.real,Real.volume_Icc]
  intro ε pe
  obtain ⟨H,pH,q⟩ := l ε pe
  refine ⟨H,pH,?_⟩
  intro η e α a v K r D A o u ad cl vol
  exact q _ e α a v r o u ad cl vol _ measurableSet_Icc Subset.rfl

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
