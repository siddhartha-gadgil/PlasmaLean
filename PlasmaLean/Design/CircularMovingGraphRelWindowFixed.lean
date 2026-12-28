/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowBalance

/-! # One physical detector common to all times, widths and measured runs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Sample


open scoped NNReal
variable {τ b h ρ ε η w Λ : ℝ} {κ : ℝ≥0}

def costWidth (w : ℝ) := 80*π*SI.light/w

theorem costWidth_pos (pw : 0 < w) : 0 < costWidth w := by
  have := light_pos
  unfold costWidth
  positivity

/-- Every location is fixed by geometry before selecting the measured run.
One chosen center works for every allowed physical half-width. -/
def FixedWidth (d : Device τ b) (w h ε η Λ : ℝ) : Prop :=
  ∃ a : ℝ, a ∈ band (h/2) Λ ∧
    ∀ u ∈ Icc w (SI.light*20), strip a u ⊆ band h (SI.light*Λ) ∧
    ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
      {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
      Singular L rate →
      ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
        Detector r a u (η * |linkedSI d ε Λ|)

theorem Shape.fixed_width (d : Device τ b) (pt : 0 < τ) (pr : 0 < ρ)
    (sh : Shape κ ρ d.v d.H) (ph : 0 < h) (hp : h ≤ ρ)
    (he : 0 < ε) (pη : 0 < η) (pw : 0 < w)
    (large : threshold τ ε (η / costWidth w) h ρ κ < d.l) :
    ∀ᶠ Λ : ℝ in atTop, FixedWidth d w h ε η Λ := by
  have pδ := div_pos pη (costWidth_pos pw)
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  unfold threshold at large
  have b := ((div_lt_iff₀ pk).mp large).trans_le
    ((mul_comm d.l _).le.trans (linked_amplitude d pr sh))
  obtain ⟨b₁,b₂⟩ := max_lt_iff.mp b
  have nz := abs_pos.mp ((div_pos pt pδ).trans b₁)
  have small : ratio ε (twoFaceCost κ) h (linked d.v d.H pulsePermeability) < η / costWidth w := by
    rw [ratio,div_lt_iff₀ (mul_pos ph (abs_pos.mpr nz))]
    exact ((div_lt_iff₀ (mul_pos pδ ph)).mp b₂).trans_eq (by ring)
  have nn : 0 ≤ ratio ε (twoFaceCost κ) h (linked d.v d.H pulsePermeability) := by
    have := carrierSI_pos
    have := magnetic_positive he
    have := twoFaceCost_pos κ
    unfold ratio
    positivity
  filter_upwards [sh.meridian d.wall ph hp,eventually_ge_atTop 26,
    eventually_ge_atTop (40/h)] with Λ ready le fit
  obtain ⟨a,m⟩ := locate ph ready.1 (sh.collar le)
  refine ⟨a,m.1,?_⟩
  intro u hu
  have sub := strip_part m.1 ((div_le_iff₀ ph).mp fit) hu.2
  refine ⟨sub,?_⟩
  intro c x y P P₀ R N Q L C tol sensors rate sg run
  have pu := pw.trans_le hu.1
  apply detector run d.wall he ready sub pu
  intro t ht
  apply (reading_ratio run he sg ready.1 ph m ⟨pu,hu.2⟩ ht nz).trans_lt
  apply mul_lt_mul_of_pos_right _ (abs_linkedSI_pos d he ready.1 nz)
  have k : 80*π*SI.light/u ≤ costWidth w :=
    div_le_div_of_nonneg_left (by have := light_pos; positivity) pw hu.1
  apply (mul_le_mul_of_nonneg_right k nn).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ (costWidth_pos pw)).mp small

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
