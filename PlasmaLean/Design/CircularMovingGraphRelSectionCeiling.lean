/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionArea

/-! # Uniform essential bound on the parallel half-plane currents -/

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


def Ceiling (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ y ∂volume.restrict (Ioo (-SI.light) SI.light),
    ‖amperes r t y‖ ≤ M

theorem ceiling (sh : PolarShape κ ρ v H) (p : 0 < ρ) (he : 0 < ε)
    (pd : 1 ≤ SI.light*Λ) :
    Ceiling r (cap ε P N L * (areaCost κ ρ * (SI.light*Λ))) := by
  have l := cap_nonneg ε P N L
  obtain ⟨g,i,a,j,b⟩ := area sh p pd
  refine ⟨mul_nonneg l (mul_nonneg (areaCost_nonneg _ _) (zero_le_one.trans pd)),?_⟩
  intro t ht
  have e : ∀ᵐ z : ℝ × Cone.Tangent ∂volume.prod volume,
      slice z.swap ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
        densitySI r t (slice z.swap) = 0 :=
    (slice_preserving.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      (off r he ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod e)] with y m k
  refine (norm_integral_le_of_norm_le (i.const_mul (cap ε P N L)) ?_).trans ?_
  · filter_upwards [k] with q hq
    by_cases h : slice (q,y) ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
    · exact (flow_bound r he t _).trans (le_mul_of_one_le_right l (b q y m h))
    have f : densitySI r t (slice (q,y)) = 0 := hq h
    simp only [flow,f,PiLp.zero_apply,ite_self,norm_zero]
    exact mul_nonneg l (a _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left j l

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
