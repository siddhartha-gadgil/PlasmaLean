/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionExact

/-! # An absolutely continuous representative of charge on actual meridians -/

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


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
variable {h : ℝ}

theorem initial_flux : ∀ᵐ s, coulombs r 0 s = 0 := by
  have a : ∀ᵐ z, normalD r 0 z = 0 := by
    filter_upwards [r.initial] with z f
    by_cases m : Dilation.back (SI.light*Λ) z ∈ W
    · simp [normalD,vesselE,indicator_of_mem
        (show z ∈ Dilation.back (SI.light*Λ) ⁻¹' W from m),(f m).1]
    simp [normalD,vesselE,indicator_of_notMem
      (show z ∉ Dilation.back (SI.light*Λ) ⁻¹' W from m)]
  have b : ∀ᵐ z : ℝ × Cone.Tangent ∂volume.prod volume, normalD r 0 (slice z.swap) = 0 :=
    (slice_preserving.comp Measure.measurePreserving_swap).quasiMeasurePreserving.ae a
  filter_upwards [Measure.ae_ae_of_ae_prod b] with s e
  exact (integral_congr_ae (show (fun q => normalD r 0 (slice (q,s))) =ᵐ[volume]
    fun _ => (0:ℝ) from e)).trans (integral_zero ..)

/-- Representative of the displacement flux selected by its initial
condition and its integral evolution on the cut. -/
def charge (s t : ℝ) := -(∫ a in (0:ℝ)..t, amperes r a s)

/-- For each time, the representative agrees with the plane integral
of the electric displacement for almost every cut in the band. -/
theorem charge_eq_flux (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ s ∂volume.restrict (band h (SI.light*Λ)), charge r s t = coulombs r t s := by
  filter_upwards [section_balance r w he ready (by simp) ht ht.1,
    ae_restrict_of_ae (initial_flux r)] with s e a
  rw [charge,e.2,a,zero_sub,neg_neg]

/-- For almost every fixed cut the representative is absolutely continuous
throughout the pulse. Its derivative cancels the true particle current
almost everywhere, with the integral balance simultaneous for all endpoint
pairs. The raw L² values on a prescribed cut need not be defined. -/
theorem charge_dynamics (he : 0 < ε) (pl : 0 < Λ) :
    ∀ᵐ s, IntervalIntegrable (fun a => amperes r a s) volume 0 10 ∧
      AbsolutelyContinuousOnInterval (charge r s) 0 10 ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
        HasDerivAt (charge r s) (-amperes r t s) t) ∧
      ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
        (∫ a in t..u, amperes r a s) = charge r s t - charge r s u := by
  filter_upwards [(amperes_space_time r he pl (by simp : (0:ℝ) ∈ Icc 0 10)
    (by simp : (10:ℝ) ∈ Icc 0 10)).prod_left_ae] with s j
  have i : IntervalIntegrable (fun a => amperes r a s) volume 0 10 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 10)).mpr j
  refine ⟨i,(i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae i.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t q ht
    have k : t ∈ uIcc (0:ℝ) 10 := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
      exact Ioo_subset_Icc_self ht
    exact (q k 0 left_mem_uIcc).neg
  intro t ht u hu
  have b (v) (hv : v ∈ Icc (0:ℝ) 10) : uIcc 0 v ⊆ uIcc (0:ℝ) 10 := by
    rw [uIcc_of_le hv.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc_right hv.2
  rw [charge,charge,neg_sub_neg,intervalIntegral.integral_interval_sub_left
    (i.mono_set (b u hu)) (i.mono_set (b t ht))]


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
