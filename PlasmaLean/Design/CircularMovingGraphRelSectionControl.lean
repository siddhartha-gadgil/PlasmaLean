/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionOscillation

/-! # Lipschitz time dependence at each fixed offset -/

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


/-- The band and the time bound are fixed before selecting an offset. -/
structure TimeControl (M : ℝ) : Prop where
  ceiling : Ceiling r M
  flux : ∀ t ∈ Icc (0:ℝ) 10, RegularFlux r SI.light t
  trace : ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
    AbsolutelyContinuousOnInterval (charge r z) 0 10 ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
        HasDerivAt (charge r z) (-amperes r t z) t
  raw : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ z ∂volume.restrict (Ioo (-SI.light) SI.light),
    charge r z t = sharpFlux r t z
  estimate : ∀ z ∈ Ioo (-SI.light) SI.light, ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    t ≤ u → ‖sharpFlux r t z - sharpFlux r u z‖ ≤ M * |u-t|

variable {r}

theorem Ceiling.control (cap : Ceiling r M) (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (sub : Ioo (-SI.light) SI.light ⊆ band h (SI.light*Λ))
    (a : ∀ t ∈ Icc (0:ℝ) 10, RegularFlux r SI.light t) : TimeControl r M := by
  refine ⟨cap,a,?_,?_,fun _ m t ht u hu le =>
    cap.oscillation wall he ready sub m ht hu le (a t ht) (a u hu)⟩
  · filter_upwards [ae_restrict_of_ae (charge_dynamics r he ready.1)] with z hz
    exact ⟨hz.2.1,hz.2.2.1⟩
  intro t ht
  filter_upwards [(a t ht).ae,ae_restrict_of_ae_restrict_of_subset sub
    (charge_eq_flux r wall he ready ht)] with z e h
  exact h.trans e.symm

theorem TimeControl.lip (q : TimeControl r M) (m : z₀ ∈ Ioo (-SI.light) SI.light) :
    LipschitzOnWith ⟨M,q.ceiling.1⟩ (fun t => sharpFlux r t z₀) (Icc 0 10) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  change dist (sharpFlux r t z₀) (sharpFlux r u z₀) ≤ M * dist t u
  rw [dist_eq_norm,Real.dist_eq]
  rcases le_total t u with le|le
  · rw [abs_sub_comm]
    exact q.estimate _ m t ht u hu le
  rw [norm_sub_rev]
  exact q.estimate _ m u hu t ht le

theorem TimeControl.ac (q : TimeControl r M) (m : z₀ ∈ Ioo (-SI.light) SI.light) :
    AbsolutelyContinuousOnInterval (fun t => sharpFlux r t z₀) 0 10 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=⟨M,q.ceiling.1⟩)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
  exact q.lip m

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
