/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionControl

/-! # Instantaneous signed section current as the time derivative of transfer -/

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


/-- The current is specified up to a null set in time on each fixed
section. The convention at non-differentiability points is Lean's
derivative convention. -/
def sectionCurrent (z t : ℝ) := -deriv (fun u => sharpFlux r u z) t

structure Law (M z : ℝ) : Prop where
  integrable : IntervalIntegrable (sectionCurrent r z) volume 0 10
  primitive : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    (∫ s in t..u, sectionCurrent r z s) = sharpFlux r t z - sharpFlux r u z
  derivative : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
    HasDerivAt (fun u => sharpFlux r u z) (-sectionCurrent r z t) t
  bound : ∀ t ∈ Ioo (0:ℝ) 10, |sectionCurrent r z t| ≤ M
  throughput : (∫ t in Ioc (0:ℝ) 10, ‖sectionCurrent r z t‖) ≤ 10*M

variable {r}

theorem TimeControl.law (q : TimeControl r M) (m : z₀ ∈ Ioo (-SI.light) SI.light) :
    Law r M z₀ := by
  have a := q.ac m
  have p (t : ℝ) (h : t ∈ Ioo (0:ℝ) 10) : |sectionCurrent r z₀ t| ≤ M := by
    rw [sectionCurrent,abs_neg,← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds h.1 h.2) (q.lip m)
  refine ⟨a.intervalIntegrable_deriv.neg,?_,?_,p,?_⟩
  · intro t ht u hu
    have b : uIcc t u ⊆ uIcc (0:ℝ) 10 := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
      exact uIcc_subset_Icc ht hu
    unfold sectionCurrent
    rw [intervalIntegral.integral_neg,(a.mono b).integral_deriv_eq_sub,neg_sub]
  · filter_upwards [ae_restrict_of_ae a.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioo] with t k h
    rw [sectionCurrent,neg_neg]
    apply DifferentiableAt.hasDerivAt
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)] at k
    exact k (Ioo_subset_Icc_self h)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Ioo (0:ℝ) 10) measure_Ioo_lt_top (f:=fun t => ‖sectionCurrent r z₀ t‖) (C:=M)
    (fun t m => by rw [norm_norm,Real.norm_eq_abs]; exact p t m)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),Real.volume_real_Ioo] at h
  norm_num at h
  simpa only [Real.norm_eq_abs,mul_comm M] using h

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
