/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneFlux

/-! # Exact charge balance at every prescribed offset -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


variable {h w u s₀ : ℝ}

theorem sharp_initial (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (s₀ : ℝ) : sharpFlux r 0 s₀ = 0 := by
  have e : ∀ᵐ x ∂volume.restrict (Ioo (-(|s₀|+1)) (|s₀|+1)), (0:ℝ) = coulombs r 0 x :=
    ae_restrict_of_ae ((initial_flux r).mono fun _ h => h.symm)
  exact (Offset.limit (continuous_const (y:=(0:ℝ))) (abs_lt.mp (lt_add_one |s₀|)) e).limUnder_eq

theorem sharp_limit (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : Ioo (-w) w ⊆ band h (SI.light*Λ))
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u)
    (a : RegularFlux r w t) (b : RegularFlux r w u) (m : s₀ ∈ Ioo (-w) w) :
    Tendsto (Offset.mean (fun s => ∫ v in t..u, amperes r v s) s₀) (𝓝[>] 0)
      (𝓝 (sharpFlux r t s₀ - sharpFlux r u s₀)) := by
  obtain ⟨F,c,e,_⟩ := a.extension
  obtain ⟨G,d,f,_⟩ := b.extension
  rw [sharpFlux,sharpFlux,(Offset.limit c m e).limUnder_eq,(Offset.limit d m f).limUnder_eq]
  apply Offset.limit (c.sub d) m
  filter_upwards [e,f,ae_restrict_of_ae_restrict_of_subset sub
    (section_balance r wall he ready ht hu le)] with x j k l
  exact (congrArg₂ (· - ·) j k).trans l.2.symm

/-- The traces use limits of transverse means. No representative of the
electric field or kinetic current on a set of zero volume is specified. -/
theorem sharp_balance (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : Ioo (-w) w ⊆ band h (SI.light*Λ))
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u)
    (a : RegularFlux r w t) (b : RegularFlux r w u) (m : s₀ ∈ Ioo (-w) w) :
    sharpTransfer r t u s₀ = sharpFlux r t s₀ - sharpFlux r u s₀ :=
  (sharp_limit r wall he ready sub ht hu le a b m).limUnder_eq

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
