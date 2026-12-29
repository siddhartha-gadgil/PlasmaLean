/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellPair

/-! # A compact background extension for each spacetime probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

open MaxwellGroup

variable {W : Set Space} {A : ℝ × Space → Space} {B : Space → Space}

theorem off (c : ContDiff ℝ 1 A) {t : ℝ} {x : Space} (h : (t,x) ∉ tsupport A) :
    A (t,x) = 0 ∧ Actual.dt A (t,x) = 0 ∧ fieldCurl (fun y => A (t,y)) x = 0 := by
  have z := fderiv_of_notMem_tsupport ℝ h
  have y : fderiv ℝ (fun y => A (t,y)) x = 0 := by
    ext v : 1
    rw [Actual.space_deriv c,z]
    rfl
  refine ⟨image_eq_zero_of_notMem_tsupport h,?_,?_⟩
  · rw [Actual.dt,z]
    rfl
  simp [fieldCurl,y,curlOp]

/-- Localize the static winding field simultaneously on every time slice
of a single test. Its curl may be nonzero off the trace of the test. -/
theorem Probe.extension (p : Probe W A) (vac : VacuumField W B) :
    ∃ Y : MaxwellGroup.State,
      (∀ᵐ z, readE (Y z) = 0 ∧ ∀ t, (t,z) ∈ tsupport A → readB (Y z) = B z) ∧
      (∀ t, (∫ z, ⟪readB (Y z),fieldCurl (fun y => A (t,y)) z⟫) = 0) ∧
      (∀ t, (∫ z, ⟪(-readE) (Y z),fieldCurl (fun y => A (t,y)) z⟫) = 0) := by
  have cp : IsCompact (Prod.snd '' tsupport A) := p.compact.isCompact.image continuous_snd
  obtain ⟨H,h,k,e⟩ := CurvedFace.cut_regular cp vac.isOpen (image_subset_iff.mpr p.support)
    le_rfl vac.contDiffOn
  have m := h.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) k
  refine ⟨RelBackground.coilState m,?_,?_,?_⟩
  · filter_upwards [RelBackground.coil_ae m] with z hz
    rw [hz,RelBackground.read_electric,RelBackground.read_magnetic]
    exact ⟨rfl,fun t ht => (e z ⟨(t,z),ht,rfl⟩).eq_of_nhds⟩
  · intro t
    let F := fun x => A (t,x)
    have cf : ContDiff ℝ 1 F := p.reg.comp (contDiff_const.prodMk contDiff_id)
    have kf : HasCompactSupport F := Actual.slices p.compact t
    have ch := h.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
    let g := fun z => cross (F z) (H z)
    have cg : ContDiff ℝ 1 g := (crossBilinear.contDiff.comp cf).clm_apply ch
    have kg : HasCompactSupport g := by
      refine kf.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
      intro x hx
      contrapose hx
      simp only [Function.mem_support,not_ne_iff] at hx ⊢
      rw [show g x = crossBilinear (F x) (H x) from rfl,hx,map_zero]
      rfl
    refine Eq.trans ?_ (integral_fieldDiv_eq_zero cg kg)
    apply integral_congr_ae
    filter_upwards [RelBackground.coil_ae m] with z hz
    unfold g
    rw [hz,RelBackground.read_magnetic,CurvedFace.curl_div_pair cf ch,
      real_inner_comm (H z)]
    by_cases u : (t,z) ∈ tsupport A
    · have j : fieldCurl H z = 0 := by
        rw [fieldCurl,(e z ⟨(t,z),u,rfl⟩).fderiv_eq]
        exact vac.curl_eq_zero z (p.support (t,z) u)
      rw [j,inner_zero_left,sub_zero]
    rw [show F z = 0 from (off p.reg u).1,inner_zero_right,sub_zero]
  intro t
  apply integral_eq_zero_of_ae
  filter_upwards [RelBackground.coil_ae m] with z hz
  rw [hz,neg_apply,RelBackground.read_electric,neg_zero,inner_zero_left]
  rfl

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
