/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionAmpere

/-! # The true six-species current as a polarization derivative -/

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

/-- Closedness is required on the whole plasma and a causal collar.
The compact extension may have curl in the undisturbed vacuum. -/
structure Probe (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) (A : Space → Space) : Prop where
  regular : ContDiff ℝ 2 A
  compact : HasCompactSupport A
  closed : ∀ z, Dilation.back Λ z ∈ core v.S v.w ∨ z ∈ MeteredRun.collar v Λ 23 →
    fieldCurl A z = 0

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    {A : Space → Space}

/-- The complete conduction current, in the normalized Maxwell units.
The electric projection includes the charged fusion products. -/
def density (t : ℝ) (z : Space) : Space :=
  readE (Discrepancy.Exterior.cellFlow masses (charges (chargeUnit ε)) (r.cells t z))

def current (A : Space → Space) (t : ℝ) :=
  ∫ z, ⟪density r t z,A z⟫

def polarization (A : Space → Space) (t : ℝ) :=
  pairing A (forced (r.run.run 0).u₀ (fun s => -r.run.J s) t)

theorem actual (A : Space → Space) :
    (fun s => pairing A (r.run.J s)) =ᵐ[volume.restrict (Ioc (0:ℝ) 10)] current r A := by
  filter_upwards [r.traces.slices,r.run.whole.current] with t tr src
  apply integral_congr_ae
  filter_upwards [tr,src] with z hz h
  rw [h,density,hz]
  rfl

theorem initial (A : Space → Space) : pairing A (r.run.run 0).u₀ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(r.run.run 0).nominal.2.2.1] with z h
  rw [h,RelBackground.read_electric,inner_zero_left]
  rfl

/-- The time-dependent magnetic term vanishes for these probes. Outside
the carrier the subtracted launch field is exactly the gradient of the
single-valued exterior correction. Thus there is no hidden cohomology
term coming from the windings or either pressure sheet. -/
theorem magnetic (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    (h : Probe v Λ A) {t : ℝ} (ht : t ∈ Icc 0 10) :
    curlPairing A (forced (r.run.run 0).u₀ (fun s => -r.run.J s) t) = 0 := by
  let u := v.correction.u ∘ Dilation.back Λ
  have cu : ContDiff ℝ 1 u :=
    v.correction.cu.comp (by unfold Dilation.back; fun_prop)
  have a := gradient_curl h.regular h.compact cu
  refine Eq.trans ?_ (show Λ * (∫ z, fderiv ℝ u z (fieldCurl A z)) = 0 by rw [a,mul_zero])
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [r.frozen_off_collar w pl ht,(r.run.run 0).nominal.2.2.1] with z hz hi
  by_cases g : Dilation.back Λ z ∈ core v.S v.w ∨ z ∈ MeteredRun.collar v Λ 23
  · rw [h.closed z g,inner_zero_right,map_zero,mul_zero]
  obtain ⟨off,free⟩ := not_or.mp g
  have bm : z ∉ MeteredRun.collar v Λ (t+13) :=
    fun e => free (cthickening_mono (show t+13 ≤ 23 by linarith [ht.2]) _ e)
  have inside : Dilation.back Λ z ∉ core v.R v.z := fun m => off (v.dom.nested m)
  have eq : (v.field H - H) (Dilation.back Λ z) = v.correction.Y (Dilation.back Λ z) := by
    simp [TraceVacuum.field,off,inside]
  have df : fderiv ℝ u z = Λ⁻¹ • fderiv ℝ v.correction.u (Dilation.back Λ z) :=
    fderiv_comp_smul Λ⁻¹
  have sm (f : Space →L[ℝ] ℝ) (z : Space) : (Λ⁻¹ • f) z = Λ⁻¹ * f z := rfl
  rw [hz bm,hi,RelBackground.read_magnetic,Function.comp_apply,eq,df,
    sm,mul_inv_cancel_left₀ pl.ne',
    v.correction.grad _ off]

theorem current_integrable (h : Probe v Λ A) :
    IntegrableOn (current r A) (Ioc 0 10) :=
  (time_integrable (h.regular.of_le (by norm_num)) h.compact
    (r.run.whole.timeInt.integrableOn)).congr_fun_ae (actual r A)

theorem balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    (h : Probe v Λ A) {t : ℝ} (ht : t ∈ Icc 0 10) :
    polarization r A t = -(∫ s in (0:ℝ)..t, current r A s) := by
  have e := ampere (h.regular.of_le (by norm_num)) h.compact ht.1
    (r.run.whole.timeInt.integrableOn) (r.run.run 0).u₀
  rw [initial,sub_zero] at e
  rw [intervalIntegral.integral_of_le ht.1,← integral_neg]
  refine e.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) (actual r A)]
    with s hs a
  rw [magnetic r w pl h (Ioc_subset_Icc_self (Ioc_subset_Ioc_right ht.2 hs)),zero_sub,a]

theorem between (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    (h : Probe v Λ A) {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) :
    (∫ s in t..u, current r A s) = polarization r A t - polarization r A u := by
  have i (s) (hs : s ∈ Icc (0:ℝ) 10) : IntervalIntegrable (current r A) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ((current_integrable r h).mono_set (Ioc_subset_Ioc_right hs.2))
  rw [balance r w pl h ht,balance r w pl h hu,neg_sub_neg,
    intervalIntegral.integral_interval_sub_left (i _ hu) (i _ ht)]

theorem displacement (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁) (pl : 0 < Λ)
    (h : Probe v Λ A) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      HasDerivAt (polarization r A) (-current r A t) t := by
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0:ℝ) ≤ 10)).mpr (current_integrable r h)
  filter_upwards [ae_restrict_of_ae i.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioo]
    with t q ht
  have k : t ∈ uIcc (0:ℝ) 10 := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Ioo_subset_Icc_self ht
  apply (q k 0 left_mem_uIcc).neg.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
  exact balance r w pl h (Ioo_subset_Icc_self ht')

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
