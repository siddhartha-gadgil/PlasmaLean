/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCoilWallExists
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Global smooth prescribed fields approximating the actual coil equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData Forms Stress CurvedFace
open scoped Classical ContDiff

variable {K : Set Space} {n : ℕ} {l : ℝ} {j : Jet K n} {a b d e : AnglePoint → Space}

/-- A smooth sequence with a uniform global bound, converging on the entire
open vessel, including any internal pressure interface. -/
def SmoothPrescription (U : Set Space) (X : Space → Space) : Prop :=
  ∃ (M : ℝ) (B : ℕ → Space → Space), 0 < M ∧
    (∀ k, ContDiff ℝ ∞ (B k) ∧ HasCompactSupport (B k) ∧ ∀ x, ‖B k x‖ ≤ M) ∧
    (∀ x ∈ U, Tendsto (fun k => B k x) atTop (𝓝 (X x))) ∧
    IntegrableOn X U ∧
    Tendsto (fun k => ∫ x in U, ‖B k x - X x‖) atTop (𝓝 0)

namespace TraceVacuum
variable (v : TraceVacuum l j a b d e) (H : Space → Space)

/-- The inner field has an exact compactly supported C¹ continuation. -/
theorem inner_extension :
    ∃ G : Space → Space, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      (∀ x ∈ closure (core v.R v.z), G =ᶠ[𝓝 x] v.F) ∧
      EqOn G (v.field H) (core v.R v.z) := by
  obtain ⟨G,c,h,t⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  exact ⟨G,c,h,t,fun x hx => by rw [field,piecewise_eq_of_mem _ _ _ hx]; exact
    (t x (subset_closure hx)).self_of_nhds⟩

private theorem blending :
    ∃ (M : ℝ) (B : ℕ → Space → Space), 0 ≤ M ∧
      (∀ k, Continuous (B k) ∧ HasCompactSupport (B k) ∧ ∀ x, ‖B k x‖ ≤ M) ∧
      ∀ x ∈ core v.S v.w, Tendsto (fun k => B k x) atTop (𝓝 (v.field H x)) := by
  obtain ⟨F,cf,kf,_,eq⟩ := v.inner_extension H
  obtain ⟨G,cg,kg,eg⟩ := cut_regular (v.dom.co.diff v.dom.oi) v.shellVac.isOpen
    v.dom.middle (by norm_num) v.shellVac.contDiffOn
  obtain ⟨χ,cχ,rχ,sχ,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    v.dom.oi isClosed_empty (empty_subset _)
  let w (k : ℕ) (x : Space) := (1-χ x)^k
  let B (k : ℕ) (x : Space) := F x + w k x • (G x - F x)
  obtain ⟨M,hm⟩ := kf.exists_bound_of_continuous cf.continuous
  obtain ⟨N,hn⟩ := (kg.sub kf).exists_bound_of_continuous (cg.continuous.sub cf.continuous)
  refine ⟨M+N,B,add_nonneg ((norm_nonneg _).trans (hm 0))
    ((norm_nonneg _).trans (hn 0)),?_,?_⟩
  · intro k
    have cw : Continuous (w k) := (continuous_const.sub cχ.continuous).pow _
    refine ⟨cf.continuous.add (cw.smul (cg.continuous.sub cf.continuous)),
      kf.add ((kg.sub kf).smul_left (f := w k)),fun x => ?_⟩
    have r := rχ (mem_range_self x)
    have h : ‖w k x‖ ≤ 1 := by
      unfold w
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr r.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr r.2) (sub_le_self _ r.1)
    refine (norm_add_le (F x) (w k x • (G x - F x))).trans (add_le_add (hm x) ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (hn x)
  intro x hx
  by_cases u : x ∈ core v.R v.z
  · have r := rχ (mem_range_self x)
    have pos : 0 < χ x := r.1.lt_of_ne (Ne.symm (show x ∈ Function.support χ by rwa [sχ]))
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr r.2)
      (sub_lt_self 1 pos)
    rw [← eq u]
    simpa [B,w] using (tendsto_const_nhds (x := F x) |>.add
      (t.smul (tendsto_const_nhds (x := G x - F x))))
  have z : χ x = 0 := Function.notMem_support.mp (by rwa [sχ])
  have gx := (eg x ⟨subset_closure hx,u⟩).self_of_nhds
  simp [B,w,z,field,u,hx,gx]

private theorem smooth_limit {U : Set Space} {X : Space → Space} (mu : MeasurableSet U)
    (cp : IsCompact (closure U)) {M : ℝ} (pm : 0 ≤ M) {B : ℕ → Space → Space}
    (bd : ∀ k, Continuous (B k) ∧ HasCompactSupport (B k) ∧ ∀ x, ‖B k x‖ ≤ M)
    (lim : ∀ x ∈ U, Tendsto (fun k => B k x) atTop (𝓝 (X x))) :
    SmoothPrescription U X := by
  let r := fun k : ℕ => (1:ℝ)/(k+1)
  have tr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G cg near sub using fun k =>
    (bd k).1.exists_contDiff_approx ⊤ (ε := fun _ => r k) continuous_const
      (fun _ => by unfold r; positivity)
  have bound (k : ℕ) (x : Space) : ‖G k x‖ ≤ M+1 := by
    have r1 : r k ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; simp
    have b := (near k x).le.trans r1
    have d := dist_triangle (G k x) (B k x) 0
    rw [dist_zero_right,dist_zero_right] at d
    linarith only [b,(bd k).2.2 x,d]
  have point (x) (hx : x ∈ U) : Tendsto (fun k => G k x) atTop (𝓝 (X x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have t := tr.add (tendsto_iff_dist_tendsto_zero.mp (lim x hx))
    rw [zero_add] at t
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => (dist_triangle _ (B k x) _).trans (add_le_add (near k x).le le_rfl)) t
  refine ⟨M+1,G,by positivity,fun k =>
    ⟨by simpa using cg k,(bd k).2.1.mono (sub k),bound k⟩,point,?_⟩
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt cp.measure_lt_top⟩
  have ae := (ae_restrict_mem (μ := volume) mu).mono point
  have xm : AEStronglyMeasurable X (volume.restrict U) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (cg k).continuous.aestronglyMeasurable) ae
  refine ⟨(integrable_const (μ := volume.restrict U) (M+1)).mono' xm ?_,?_⟩
  · exact ae.mono fun x hx => le_of_tendsto hx.norm (Eventually.of_forall fun n => bound n x)
  rw [← integral_zero Space ℝ (μ := volume.restrict U)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (M+1)+(M+1))
    (fun k => ((cg k).continuous.aestronglyMeasurable.sub xm).norm)
    (integrable_const _) ?_ ?_
  · intro k
    filter_upwards [ae] with x hx
    rw [Real.norm_eq_abs,abs_norm]
    exact (norm_sub_le _ _).trans
      (add_le_add (bound _ _) (le_of_tendsto hx.norm (Eventually.of_forall fun n => bound n x)))
  filter_upwards [ae] with x hx
  simpa using (hx.sub (tendsto_const_nhds (x := X x))).norm

/-- The physical piecewise field is an L¹ limit on the outer core of globally
bounded compactly supported smooth fields, with one bound for all stages. -/
theorem field_smooth_prescription : SmoothPrescription (core v.S v.w) (v.field H) := by
  obtain ⟨_,_,pm,bd,lim⟩ := v.blending H
  exact smooth_limit v.dom.oo.measurableSet v.dom.co pm bd lim

end TraceVacuum
end PlasmaLean.Circular.Construction.Flow.Persist
