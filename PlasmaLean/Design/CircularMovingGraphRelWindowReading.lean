/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowSlab

/-! # A meridional detector of fixed physical width throughout the pulse -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {a₁ b h M : ℝ}

theorem plane_restricted {F : Space → ℝ} (i : Integrable F) (a b : ℝ) :
    (∫ η in strip a b, ‖plane F η‖) ≤ ∫ z in slabAt a b, ‖F z‖ := by
  have eq : plane ((slabAt a b).indicator F) = (strip a b).indicator (plane F) := by
    funext η
    by_cases e : η ∈ strip a b
    · rw [indicator_of_mem e]
      unfold plane
      apply integral_congr_ae
      filter_upwards with q
      exact indicator_of_mem (show slice (q,η) ∈ slabAt a b from e) _
    rw [indicator_of_notMem e,plane]
    apply integral_eq_zero_of_ae
    filter_upwards with q
    exact indicator_of_notMem (show slice (q,η) ∉ slabAt a b from e) _
  have j := plane_norm (i.indicator (slab_meas a b))
  rw [eq] at j
  simp only [norm_indicator_eq_indicator_norm] at j
  rwa [integral_indicator (show MeasurableSet (strip a b) from measurableSet_Ioo),
    integral_indicator (slab_meas a b)] at j

theorem strip_current (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ)
    (m : Located v h M Λ a₁) (pb : b ≤ SI.light * 20) (ht : t ∈ Icc 0 10) :
    (∫ η in strip a₁ b, ‖amperes r t η‖) ≤
      160*π*SI.light * (carrierSI * M / h * (SI.light*Λ)) := by
  have i := (flow_slice r he pl ht).1
  apply (plane_restricted i a₁ b).trans
  apply local_absolute r he sg pl m pb ht i
  intro z
  unfold flow
  split
  · exact PiLp.norm_apply_le _ _
  simp

def reading (a b t : ℝ) := (∫ η in strip a b, ‖amperes r t η‖) / (2*b)
def signedReading (a b t : ℝ) := (∫ η in strip a b, amperes r t η) / (2*b)
def electricReading (a b t : ℝ) := (∫ η in strip a b, coulombs r t η) / (2*b)

theorem reading_le (pb : 0 < b) (a t : ℝ) : |signedReading r a b t| ≤ reading r a b t := by
  rw [signedReading,reading,abs_div,abs_of_pos (by positivity : 0 < 2*b),← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)

theorem reading_ratio (he : 0 < ε) (sg : Singular L rate) (pl : 0 < Λ)
    (ph : 0 < h) (m : Located v h M Λ a₁) (pb : b ∈ Ioc 0 (SI.light*20))
    (ht : t ∈ Icc 0 10) {A : ℝ} (a : A ≠ 0) :
    reading r a₁ b t ≤ (80*π*SI.light/b) * ratio ε M h A *
      |(SI.light*Λ)/magneticUnit ε * A| := by
  rw [mul_assoc _ (ratio _ _ _ _),ratio_identity he ph (mul_pos light_pos pl) a]
  exact (div_le_div_of_nonneg_right (strip_current r he sg pl m pb.2 ht)
    (mul_nonneg (by norm_num) pb.1.le)).trans_eq (by ring)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
