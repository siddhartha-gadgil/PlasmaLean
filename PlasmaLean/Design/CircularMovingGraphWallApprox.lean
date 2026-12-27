/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlope

/-! # The second bulk correction as a boundary integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

def Approximates (D : Set Space) (V X : Space → Space) (m : ℝ) : Prop :=
  ∃ Y : ℕ → Space → Space, (∀ n, ContDiff ℝ 1 (Y n) ∧ tsupport (Y n) ⊆ tsupport V) ∧
    Tendsto (fun n => ∫ x in D, fieldDiv (Y n) x) atTop (𝓝 m) ∧
    ∀ (Ψ : Space ≃ₜ Space) (i : CurvedFace), RegularMove Ψ →
      (∀ q, movedPoint Ψ i q ∈ closure D) →
      Tendsto (fun n => movedFlux Ψ i (Y n)) atTop (𝓝 (movedFlux Ψ i X))

/-- The displacement vanishes near the wall. No extension of the
curl-free condition beyond the plasma is assumed here. -/
theorem approximate_second {D : Set Space} (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (cv : ContDiff ℝ 2 V) (kv : HasCompactSupport V) (cb : ContDiff ℝ 1 B) (p : ℝ)
    (curl : ∀ x ∈ D, fieldCurl B x = 0) (div : ∀ x ∈ D, fieldDiv B x = 0) :
    Approximates D V (endFlux V B p) ((∫ x in D, second V B p x) - Load.energy D (frozen V B)) := by
  let f (x : Space) := ⟪B x,V x⟫
  have cf : ContDiff ℝ 1 f := cb.inner ℝ (cv.of_le (by norm_num))
  have kf : HasCompactSupport f := kv.mono fun y m h =>
    m (by simp [f,show V y = 0 from h])
  obtain ⟨u,cu,lim⟩ := smooth_potential cf kf
  have cg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (cf.continuous_fderiv one_ne_zero)
  let Y n := slope V B p (gradient (u n))
  have cy (n) : ContDiff ℝ 1 (Y n) := slope_smooth cv cb p (cu n)
  refine ⟨Y,fun n => ⟨cy n,?_⟩,?_,?_⟩
  · refine closure_minimal ?_ (isClosed_tsupport V)
    intro y hy
    by_contra nv
    have h := image_eq_zero_of_notMem_tsupport nv
    exact hy (by simp [Y,slope,secondFlux,volumeFlux,h,cross,crossProduct])
  · let R := fieldDiv (secondFlux V B p)
    have cr : Continuous R := by
      unfold R
      rw [trace_eq]
      exact divergenceCLM.continuous.comp ((second_smooth cv cb p).continuous_fderiv one_ne_zero)
    have cq : Continuous (frozen V B) := by
      have a : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
        (crossBilinear.contDiff.comp (cv.of_le (by norm_num))).clm_apply cb
      have b := a.continuous_fderiv one_ne_zero
      unfold frozen fieldCurl curlOp
      fun_prop
    have : IsFiniteMeasure (volume.restrict D) :=
      ⟨by simpa using (measure_mono subset_closure).trans_lt (cp.measure_lt_top (μ := volume))⟩
    have e : (∫ x in D, second V B p x) - Load.energy D (frozen V B) =
        ∫ x in D, ⟪frozen V B x,gradient f x⟫ - R x := by
      have sub : D ⊆ closure D := subset_closure
      have ib := ((cq.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) cp).mono_set sub
      have ic := (((cq.inner cg).sub cr).continuousOn.integrableOn_compact (μ := volume) cp).mono_set sub
      rw [Load.energy,sub_eq_iff_eq_add]
      erw [← integral_add ic ib]
      apply setIntegral_congr_fun md
      intro x hx
      rw [second_div cv cb p (curl x hx) (div x hx)]
      simp only [R,f,Pi.sub_apply,Pi.pow_apply]
      ring
    have sy (n : ℕ) (x : Space) := slope_div cv cb p (cu n) x
    simp only [Y,sy,e]
    have sub : ∀ᵐ x ∂volume.restrict D, x ∈ closure D :=
      (ae_restrict_mem md).mono fun _ h => subset_closure h
    refine limit_integral cp sub
      (fun n => (cq.inner (gradient_test (cu n)).1.continuous).sub cr) ((cq.inner cg).sub cr) ?_
    intro x
    exact (((cq.tendsto x).comp tendsto_snd).inner (lim x)).sub ((cr.tendsto x).comp tendsto_snd)
  · intro Ψ i reg _
    have cc : Continuous (fun y => cross (V y) (B y)) :=
      (crossBilinear.continuous.comp cv.continuous).clm_apply cb.continuous
    have cs := (second_smooth cv cb p).continuous
    have ct := crossBilinear.continuous.comp cc
    refine flux_limit reg i (fun n => (cy n).continuous) ((ct.clm_apply cg).sub cs) ?_
    intro x
    have cc' : Continuous (fun u : (Space →L[ℝ] Space) × Space => u.1 u.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ((cc'.tendsto _).comp
      (((ct.tendsto x).comp tendsto_snd).prodMk_nhds (lim x))).sub ((cs.tendsto x).comp tendsto_snd)

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
