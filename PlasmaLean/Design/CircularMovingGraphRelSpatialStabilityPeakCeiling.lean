/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFlow

/-! # Unfiltered section-current ceiling with a physical cutoff -/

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


variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}

open Stability.Peak
variable {X : ℝ}

theorem physical_ceiling (late : Late r.run X) (c : Continuous H) (sg : Sample.Singular L rate)
    (sh : PolarShape κ ρ v H) (p : 0 < ρ) (he : 0 < ε) (pd : 1 ≤ SI.light*Λ) :
    Ceiling r (cap ε P N X * (areaCost κ ρ * (SI.light*Λ))) := by
  have l := cap_nonneg ε P N X
  obtain ⟨g,i,a,j,b⟩ := area sh p pd
  refine ⟨mul_nonneg l (mul_nonneg (areaCost_nonneg _ _) (zero_le_one.trans pd)),?_⟩
  intro t ht
  have e : ∀ᵐ z : ℝ × Cone.Tangent ∂volume.prod volume,
      (slice z.swap ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
        densitySI r t (slice z.swap) = 0) ∧ ‖flow r t (slice z.swap)‖ ≤ cap ε P N X :=
    (slice_preserving.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      ((off r he ht).and (physical_flow late c sg he ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod e)] with y m k
  refine (norm_integral_le_of_norm_le (i.const_mul (cap ε P N X)) ?_).trans ?_
  · filter_upwards [k] with q hq
    by_cases h : slice (q,y) ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
    · exact hq.2.trans (le_mul_of_one_le_right l (b q y m h))
    have f : densitySI r t (slice (q,y)) = 0 := hq.1 h
    simp only [flow,f,PiLp.zero_apply,ite_self,norm_zero]
    exact mul_nonneg l (a _)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left j l

variable {τ η : ℝ}

/-- Geometry is chosen before the regularization, launch perturbation and path
budget. The amplitude comparison no longer involves the stopping cutoff. -/
def PhysicalCurrents (d : Device τ b) (κ : ℝ≥0) (ρ ε Λ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Rel.Kernel.Zone d.a c 1} {y : Rel.Kernel.Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ},
    Sample.Singular L rate →
    ∀ (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol) (X : ℝ),
      Late r.run X →
      let M := cap ε P N X * (areaCost κ ρ * (SI.light*Λ))
      TimeControl r M ∧
      (∀ z ∈ Ioo (-SI.light) SI.light, Law r M z) ∧
      ∀ η : ℝ, 0 < η → amplitude κ ρ ε η (cap ε P N X) < d.l → M < η * |linkedSI d ε Λ|

theorem physical_currents (d : Device τ b) (sh : PolarShape κ ρ d.v d.H) (pr : 0 < ρ)
    (he : 0 < ε) (pη : 0 < η) (large : meridianThreshold κ ρ ε (η/18) SI.light < d.l) :
    ∀ᶠ Λ in atTop, PhysicalCurrents d κ ρ ε Λ := by
  have l := light_pos
  filter_upwards [PolarShape.sharp_sections d pr sh he pη large,
    sh.1.meridian d.wall pr le_rfl,eventually_ge_atTop (1/SI.light),
    eventually_ge_atTop (40/ρ)] with Λ k ready sz h
  have e : 1 ≤ SI.light*Λ := by rw [mul_comm]; exact (div_le_iff₀ l).mp sz
  have sub := strip_part (center_mem pr ready.1) ((div_le_iff₀ pr).mp h)
    (show SI.light ≤ SI.light*20 by linarith)
  rw [strip_origin] at sub
  intro c x y P P₀ R N Q L C tol s rate sg r X hX
  have a := (physical_ceiling hX d.field_continuous sg sh pr he e).control d.wall he ready sub (k sg r).1
  exact ⟨a,fun _ => a.law,fun _ p => amplitude_bound sh.1 pr he ready.1 p⟩

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
