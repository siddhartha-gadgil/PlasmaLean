/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionLaw

/-! # Agreement of the derivative with the kinetic current on almost every section -/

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

namespace Sections

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}


variable {r}

theorem TimeControl.recovery (q : TimeControl r M) :
    ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      (∀ t ∈ Icc (0:ℝ) 10, sharpFlux r t z = charge r z t) ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), sectionCurrent r z t = amperes r t z := by
  obtain ⟨T,u,c,d⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=10)).isSeparable.exists_countable_dense_subset
  have a : ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
      ∀ t ∈ T, charge r z t = sharpFlux r t z := (ae_ball_iff c).mpr (fun _ m => q.raw _ (u m))
  filter_upwards [q.trace,a,ae_restrict_mem measurableSet_Ioo] with z h k l
  have b := h.1.continuousOn
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)] at b
  have e : EqOn (charge r z) (fun t => sharpFlux r t z) (Icc (0:ℝ) 10) :=
    EqOn.of_subset_closure (fun t ht => k t ht) b (q.lip l).continuousOn u d
  refine ⟨fun _ m => (e m).symm,?_⟩
  filter_upwards [h.2,ae_restrict_mem measurableSet_Ioo] with t p ht
  have v : charge r z =ᶠ[𝓝 t] (fun t => sharpFlux r t z) :=
    by filter_upwards [Icc_mem_nhds ht.1 ht.2] with _ i using e i
  rw [sectionCurrent,← v.deriv_eq,p.deriv,neg_neg]

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
