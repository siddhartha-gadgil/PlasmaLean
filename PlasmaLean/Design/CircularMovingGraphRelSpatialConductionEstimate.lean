/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionTrace

/-! # Whole-pulse estimates for a family of fixed meridional cuts -/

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

/-- Time integral of the magnitude of the signed SI conduction current.
The unit is the coulomb. -/
def throughput (s : ℝ) := ∫ t in Ioc (0:ℝ) 10, ‖amperes r t s‖

theorem throughput_nonneg (s : ℝ) : 0 ≤ throughput r s :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem throughput_meas (he : 0 < ε) : Measurable (throughput r) :=
  ((amperes_meas r he).norm.integral_prod_left' (μ:=volume.restrict (Ioc (0:ℝ) 10))).measurable

theorem throughput_bound (he : 0 < ε) (pl : 0 < Λ) {M : ℝ} (w : CollarBound v M Λ) :
    Integrable (throughput r) ∧
    (∫ s, throughput r s) ≤ 10 * (cap ε P N L * (M * (SI.light*Λ)^2)) := by
  have i := (amperes_space_time r he pl (by simp : (0:ℝ) ∈ Icc 0 10)
    (by simp : (10:ℝ) ∈ Icc 0 10)).norm
  refine ⟨i.integral_prod_right,?_⟩
  rw [show (∫ s, throughput r s) = ∫ z, ‖Function.uncurry (amperes r) z‖
    ∂(volume.restrict (Ioc (0:ℝ) 10)).prod volume from (integral_prod_symm _ i).symm,
    integral_prod _ i]
  let K := cap ε P N L * (M * (SI.light*Λ)^2)
  refine (setIntegral_mono_on i.integral_prod_left
    (show IntegrableOn (fun _ : ℝ => K) (Ioc 0 10) from integrable_const _)
    measurableSet_Ioc (fun t ht => amperes_bound r he pl w (Ioc_subset_Icc_self ht))).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num [K]

theorem charge_bound {s : ℝ} (i : IntervalIntegrable (fun a => amperes r a s) volume 0 10)
    {t : ℝ} (ht : t ∈ Icc 0 10) : ‖charge r s t‖ ≤ throughput r s := by
  rw [charge,norm_neg,intervalIntegral.integral_of_le ht.1]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 10)).mp i.norm)
    (ae_of_all _ (fun _ => norm_nonneg _))
  exact ae_of_all _ (fun _ h => Ioc_subset_Ioc_right ht.2 h)

variable {h M k : ℝ}

/-- A bound in metres on the set of cuts in a band for which the total
absolute conduction exceeds any specified charge threshold `k`. -/
theorem high_throughput (he : 0 < ε) (pl : 0 < Λ) (w : CollarBound v M Λ)
    (pk : 0 < k) (h : ℝ) :
    volume.real ({s | k ≤ throughput r s} ∩ band h (SI.light*Λ)) ≤
      10 * (cap ε P N L * (M * (SI.light*Λ)^2)) / k := by
  obtain ⟨i,b⟩ := throughput_bound r he pl w
  have p : 0 ≤ᵐ[volume] throughput r := ae_of_all _ (throughput_nonneg r)
  have a := mul_meas_ge_le_integral_of_nonneg
    (ae_restrict_of_ae (s:=band h (SI.light*Λ)) p) i.restrict k
  rw [measureReal_restrict_apply (measurableSet_le measurable_const (throughput_meas r he))] at a
  rw [le_div_iff₀ pk,mul_comm]
  exact a.trans ((setIntegral_le_integral i p).trans b)

/-- A single exceptional set works at every time for the absolutely
continuous representative. A threshold proportional to reference area
gives a bound on exceptional width independent of scale. -/
theorem exceptional_cuts (he : 0 < ε) (pl : 0 < Λ) (w : CollarBound v M Λ)
    (pk : 0 < k) (h : ℝ) :
    ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ band h (SI.light*Λ) ∧
      volume.real bad ≤ 10 * cap ε P N L * M / k ∧
      ∀ᵐ s ∂volume.restrict (band h (SI.light*Λ) \ bad),
        throughput r s < k * (SI.light*Λ)^2 ∧
        ∀ t ∈ Icc (0:ℝ) 10, ‖charge r s t‖ < k * (SI.light*Λ)^2 := by
  have pd := mul_pos light_pos pl
  let q := k * (SI.light*Λ)^2
  let bad := {s | q ≤ throughput r s} ∩ band h (SI.light*Λ)
  have m : MeasurableSet bad :=
    (measurableSet_le measurable_const (throughput_meas r he)).inter measurableSet_Ioo
  refine ⟨bad,m,inter_subset_right,?_,?_⟩
  · apply (high_throughput r he pl w (show 0 < q from mul_pos pk (pow_pos pd _)) h).trans_eq
    unfold q
    field_simp [light_pos.ne']
  filter_upwards [ae_restrict_of_ae (charge_dynamics r he pl),
    ae_restrict_mem (show MeasurableSet (band h (SI.light*Λ) \ bad) from
      measurableSet_Ioo.diff m)] with s e a
  have lt : throughput r s < q := lt_of_not_ge (fun p => a.2 ⟨p,a.1⟩)
  exact ⟨lt,fun _ ht => lt_of_le_of_lt (charge_bound r e.1 ht) lt⟩


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
