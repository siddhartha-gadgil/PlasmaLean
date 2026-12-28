/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneMean

/-! # The sharp meridional displacement and the net charge across a prescribed cut -/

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


variable {h w u : ℝ}

/-- Symmetric transverse limit of the physical displacement flux.
The subsequent statements prove existence on the indicated band. -/
def sharpFlux (t x : ℝ) := limUnder (𝓝[>] 0) (Offset.mean (coulombs r t) x)

/-- Signed charge crossing a fixed half-plane over a time interval.
Time integration precedes the transverse trace. -/
def sharpTransfer (t u x : ℝ) :=
  limUnder (𝓝[>] 0) (Offset.mean (fun s => ∫ a in t..u, amperes r a s) x)

structure RegularFlux (w : ℝ) (t : ℝ) : Prop where
  extension : ∃ F : ℝ → ℝ, Continuous F ∧
    (∀ᵐ x ∂volume.restrict (Ioo (-w) w), F x = coulombs r t x) ∧
    ∀ a b, F b - F a = ∫ s in a..b, chargeShift r t s

theorem regular_flux (wall : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (sg : Singular L rate) (ready : Ready v W h Λ) (pw : 0 < w)
    (sep : SeparatedBand v (SI.light*Λ) (2*w)) (sub : Ioo (-(2*w)) (2*w) ⊆ band h (SI.light*Λ))
    (ht : t ∈ Icc 0 10) : RegularFlux r w t := by
  refine ⟨Offset.recover pw (coulombs_int r wall ready.1 ht) (shift_int r t) ?_⟩
  intro k c p m
  apply offset_gauss r wall he sg ready sep sub c p _ ht
  exact m.trans (fun _ e => ⟨by linarith [e.1],by linarith [e.2]⟩)

variable {r} {s₀ : ℝ}

theorem RegularFlux.limit (a : RegularFlux r w t) (m : s₀ ∈ Ioo (-w) w) :
    Tendsto (Offset.mean (coulombs r t) s₀) (𝓝[>] 0) (𝓝 (sharpFlux r t s₀)) := by
  obtain ⟨F,c,e,_⟩ := a.extension
  have k := Offset.limit c m e
  rwa [sharpFlux,k.limUnder_eq]

theorem RegularFlux.continuous (a : RegularFlux r w t) :
    ContinuousOn (sharpFlux r t) (Ioo (-w) w) := by
  obtain ⟨F,c,e,_⟩ := a.extension
  exact c.continuousOn.congr (fun _ m => (Offset.limit c m e).limUnder_eq)

theorem RegularFlux.ae (a : RegularFlux r w t) :
    ∀ᵐ s ∂volume.restrict (Ioo (-w) w), sharpFlux r t s = coulombs r t s := by
  obtain ⟨F,c,e,_⟩ := a.extension
  filter_upwards [e,ae_restrict_mem measurableSet_Ioo] with s es m
  exact (Offset.limit c m e).limUnder_eq.trans es

theorem RegularFlux.difference (a : RegularFlux r w t) {x y : ℝ}
    (m : x ∈ Ioo (-w) w) (n : y ∈ Ioo (-w) w) :
    sharpFlux r t y - sharpFlux r t x = ∫ s in x..y, chargeShift r t s := by
  obtain ⟨F,c,e,g⟩ := a.extension
  rw [sharpFlux,sharpFlux,(Offset.limit c m e).limUnder_eq,(Offset.limit c n e).limUnder_eq,g]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
