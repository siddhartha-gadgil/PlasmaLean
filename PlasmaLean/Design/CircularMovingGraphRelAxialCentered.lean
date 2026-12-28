/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialEstimate

/-! # Uniform meridional bounds with one predetermined Maxwell detector -/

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


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open Sample

variable {τ b h ρ ε η w Λ : ℝ} {κ : ℝ≥0}

/-- An absolute bound for every plane through the axis, and Maxwell
balance with its electric reading on the fixed forward meridian. -/
def Centered (d : Device τ b) (w h ε η Λ : ℝ) : Prop :=
  ∀ u ∈ Icc w (SI.light*20), strip 0 u ⊆ band h (SI.light*Λ) ∧
    ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
      {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
      Singular L rate →
      ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
        Detector r 0 u (η * |linkedSI d ε Λ|) ∧
          ∀ φ ∈ Icc (0:ℝ) π, ∀ t ∈ Icc (0:ℝ) 10,
            meridionalRead r φ u t < η * |linkedSI d ε Λ|

theorem center_mem (ph : 0 < h) (pl : 0 < Λ) : 0 ∈ band (h/2) Λ := by
  have b : 0 < Λ*(h/2) := by positivity
  exact ⟨neg_lt_zero.mpr b,b⟩

theorem Centered.fixed {d : Device τ b} (a : Centered d w h ε η Λ)
    (ph : 0 < h) (pl : 0 < Λ) : FixedWidth d w h ε η Λ := by
  refine ⟨0,center_mem ph pl,?_⟩
  intro u hu
  refine ⟨(a u hu).1,?_⟩
  intro c x y P P₀ R N Q L C tol s rate sg r
  exact ((a u hu).2 sg r).1

theorem PolarShape.centered (d : Device τ b) (pr : 0 < ρ)
    (sh : PolarShape κ ρ d.v d.H) (ph : 0 < h) (hp : h ≤ ρ)
    (he : 0 < ε) (pη : 0 < η) (pw : 0 < w)
    (large : meridianThreshold κ ρ ε η w < d.l) :
    ∀ᶠ Λ : ℝ in atTop, Centered d w h ε η Λ := by
  filter_upwards [sh.1.meridian d.wall ph hp,eventually_ge_atTop (1/SI.light),
    eventually_ge_atTop (40/h)] with Λ ready le fit
  have sz := (div_le_iff₀ light_pos).mp le
  rw [mul_comm Λ] at sz
  intro u hu
  have sub := strip_part (center_mem ph ready.1) ((div_le_iff₀ ph).mp fit) hu.2
  refine ⟨sub,?_⟩
  intro c x y P P₀ R N Q L C tol s rate sg r
  have pu := pw.trans_le hu.1
  have bu : u ∈ Icc w (40*SI.light) := ⟨hu.1,hu.2.trans (by linarith [light_pos])⟩
  have all := fun φ (p : φ ∈ Icc (0:ℝ) π) t (ht : t ∈ Icc (0:ℝ) 10) =>
    meridional_small r sh pr he sg ready.1 sz pη p pw bu large ht
  refine ⟨detector r d.wall he ready sub pu ?_,all⟩
  intro t ht
  exact (central_le r he ready.1 pu ht).trans_lt (all 0 ⟨le_rfl,pi_pos.le⟩ t ht)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
