/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadGap
public import PlasmaLean.Design.CircularMovingCrossGauss
public import PlasmaLean.Design.CircularMovingDoubleExtension

/-! # Wall estimates for independent continuous normal heights -/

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
namespace CurvedFace


/-- Trace tested in each constant direction against arbitrary closed forms. -/
def LoadStokes (i : CurvedFace) (D : Set Space) : Prop :=
  ∃ K : Set Space, IsClosed K ∧ Disjoint K (range i.toTestFace.map) ∧
    ∀ A, ClosedTest (closure D) A → ∀ u : Space → ℝ, ContDiff ℝ 2 u →
    HasCompactSupport u → (∀ x ∈ K, u x = 0) → ∀ e : Space, ‖e‖ = 1 →
    (SmoothBoundary.cell (fun q => i.area q * u (i.toTestFace.map q) *
      ⟪cross (i.N q) e,A (i.toTestFace.map q)⟫))^2 ≤ dirichlet u * ∫ x in D, ‖A x‖^2

private theorem eval_inner {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]


private theorem crossBound {U : Set Space} (mu : MeasurableSet U)
    {a : Space → Space} (ca : ContDiff ℝ 1 a) (curl : ∀ x ∈ U, fieldCurl a x = 0)
    (ma : MemLp a 2 (volume.restrict U)) {f : Space → ℝ} (cf : ContDiff ℝ 2 f)
    (kf : HasCompactSupport f) (e : Space) (unit : ‖e‖ = 1) :
    (∫ x in U, fieldDiv (fun y => f y • cross e (a y)) x)^2 ≤
      dirichlet f * ∫ x in U, ‖a x‖^2 := by
  let W := fun y => cross e (a y)
  have cw : ContDiff ℝ 1 W := (crossBilinear e).contDiff.comp ca
  have c := cf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have low (x) : ‖W x‖ ≤ ‖a x‖ := by simpa [unit] using norm_cross_le e (a x)
  have mw : MemLp W 2 (volume.restrict U) :=
    ma.mono cw.continuous.aestronglyMeasurable (Eventually.of_forall low)
  have mf := test_gradient_mem U cf kf
  have eq : (∫ x in U, fieldDiv (fun y => f y • cross e (a y)) x) =
      ⟪mf.toLp _, mw.toLp _⟫ := by
    rw [eval_inner]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem mu] with x hx
    have d : fieldDiv W x = 0 := by
      exact cross_div_zero (differentiableAt_const e) (ca.differentiable one_ne_zero x)
        (by simp [fieldCurl,curlOp]) (curl x hx)
    change fieldDiv (fun y => f y • W y) x = ⟪gradient f x,W x⟫
    rw [fieldDiv_smul (c.differentiable one_ne_zero x) (cw.differentiable one_ne_zero x),
      d,mul_zero,add_zero,QSRank.along,inner_gradient_left]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (mf.toLp _) (mw.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    eval_inner mf mf,eval_inner mw mw] at h
  simp only [real_inner_self_eq_norm_sq] at h
  rw [eq]
  have bd := dirichlet_bound c kf U
  refine h.trans (mul_le_mul bd ?_ (integral_nonneg fun _ => sq_nonneg _)
    ((integral_nonneg fun _ => sq_nonneg _).trans bd))
  apply integral_mono (memLp_two_iff_integrable_sq_norm mw.aestronglyMeasurable |>.mp mw)
    (memLp_two_iff_integrable_sq_norm ma.aestronglyMeasurable |>.mp ma)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (low x) 2


theorem loadStokes_local (i : CurvedFace) {D U V : Set Space} (md : MeasurableSet D)
    (cp : IsCompact (closure D)) (mu : MeasurableSet U) (sub : D ⊆ U)
    (inc : range i.toTestFace.map ⊆ closure U) (op : IsOpen V)
    (sv : range i.toTestFace.map ⊆ V) (side : V ∩ U ⊆ D)
    (gauss : ∀ Y : Space → Space, ContDiff ℝ 1 Y → HasCompactSupport Y →
      (∫ x in U, fieldDiv Y x)^2 = (∫ q, flux i Y q ∂cellMeasure)^2) :
    i.LoadStokes D := by
  obtain ⟨δ,pδ,near⟩ := i.emb.periodicTorus.isCompact_range_torusMap.exists_cthickening_subset_open op sv
  let T := range i.toTestFace.map
  have ds : T ⊆ closure D := by
    intro x hx
    apply closure_mono side
    exact mem_closure_iff.mpr fun W ow hw => by
      obtain ⟨y,⟨hy,hv⟩,hu⟩ := mem_closure_iff.mp (inc hx) (W ∩ V)
        (ow.inter op) ⟨hw,sv hx⟩
      exact ⟨y,hy,hv,hu⟩
  refine ⟨(thickening δ T)ᶜ,isOpen_thickening.isClosed_compl,
    disjoint_left.mpr (fun _ a b => a (self_subset_thickening pδ T b)),?_⟩
  rintro A ⟨Ω,o,h,c,cl⟩ u cu ku zu e he
  obtain ⟨B,cb,_,eq⟩ := cut_regular cp o h (by norm_num) c
  let Y := fun y => u y • cross e (B y)
  have cy : ContDiff ℝ 1 Y := (cu.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul
    ((crossBilinear e).contDiff.comp cb)
  have zone : tsupport Y ⊆ V := by
    refine subset_trans (closure_minimal ?_ isClosed_cthickening) near
    intro x hx
    apply thickening_subset_cthickening
    by_contra hn
    exact hx (by simp [Y,zu x hn])
  have loc : (∫ x in D, fieldDiv Y x) = ∫ x in U, fieldDiv Y x := by
    rw [← integral_indicator md,← integral_indicator mu]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (sub hx)]
    rw [indicator_of_notMem hx]
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu]
      have z : x ∉ tsupport Y := fun hx' => hx (side ⟨zone hx',hu⟩)
      rw [fieldDiv,(notMem_tsupport_iff_eventuallyEq.mp z).fderiv_eq]
      simp [divOp]
    rw [indicator_of_notMem hu]
  have curl (x) (hx : x ∈ D) : fieldCurl B x = 0 := by
    rw [fieldCurl,(eq x (subset_closure hx)).fderiv_eq]
    exact cl x (h (subset_closure hx))
  have mb : MemLp B 2 (volume.restrict D) :=
    (memLp_two_iff_integrable_sq_norm cb.continuous.aestronglyMeasurable).mpr
      (((cb.continuous.norm.pow 2).continuousOn.integrableOn_compact cp).mono_set subset_closure)
  have b := crossBound md cb curl mb cu ku e he
  have same : (∫ x in D, ‖B x‖^2) = ∫ x in D, ‖A x‖^2 := by
    apply setIntegral_congr_fun md
    intro x hx
    dsimp only
    rw [(eq x (subset_closure hx)).self_of_nhds]
  rw [same,loc,gauss Y cy ku.smul_right] at b
  have a : Continuous (A ∘ i.toTestFace.map) :=
    c.continuousOn.comp_continuous i.ak.continuous (fun q => h (ds (mem_range_self q)))
  have n := (crossBilinear.continuous.comp i.cn).clm_apply (continuous_const (y := e))
  have cont := ((jac_cont i.toClockFace).mul (cu.continuous.comp i.ak.continuous)).mul (n.inner a)
  erw [cell_eq cont]
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => z^2) ?_)) b
  apply integral_congr_ae
  filter_upwards with q
  have triple (r s t : Space) : ⟪cross r s,t⟫ = ⟪cross s t,r⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  change i.area q * u _ * ⟪cross (i.N q) e,A _⟫ = flux i Y q
  simp only [SmoothBoundary.flux,Y,real_inner_smul_left,(eq _ (ds (mem_range_self q))).self_of_nhds,
    triple (i.N q),mul_assoc]
  rfl

private theorem openInside (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

theorem loadStokes_core (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z))) :
    i.LoadStokes (core i.R i.z) := by
  refine i.loadStokes_local (openInside i).measurableSet cp (openInside i).measurableSet
    Subset.rfl ?_ isOpen_univ (subset_univ _) inter_subset_right ?_
  · rw [i.closure_core_eq oi]
    exact subset_union_right
  intro Y c _
  rw [core_gauss i oi axis cp c,neg_sq]

theorem loadStokes_vacuum (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (cp : IsCompact (closure (core i.R i.z)))
    {D V : Set Space} (md : MeasurableSet D) (cd : IsCompact (closure D))
    (sd : D ⊆ (core i.R i.z)ᶜ) (op : IsOpen V)
    (sv : range i.toTestFace.map ⊆ V) (side : V ∩ (core i.R i.z)ᶜ ⊆ D) :
    i.LoadStokes D := by
  refine i.loadStokes_local md cd (openInside i).measurableSet.compl sd
    (fun _ h => subset_closure (disjoint_left.mp i.core_off.symm h)) op sv side ?_
  intro Y c k
  rw [exterior_gauss i oi axis cp c k]

theorem loadStokes_shell (j i : CurvedFace) (oj : j.Outward (core j.R j.z))
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core j.R j.z)
    (cj : IsCompact (closure (core j.R j.z))) (ci : IsCompact (closure (core i.R i.z)))
    (nest : closure (core j.R j.z) ⊆ core i.R i.z) :
    j.LoadStokes (middleDomain j i) ∧ i.LoadStokes (middleDomain j i) := by
  have md := (openInside i).measurableSet.diff (openInside j).measurableSet
  have cp : IsCompact (closure (middleDomain j i)) :=
    ci.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  constructor
  · refine j.loadStokes_vacuum oj axis cj md cp (fun _ h => h.2) (openInside i) ?_ Subset.rfl
    apply Subset.trans _ nest
    rw [j.closure_core_eq oj]
    exact subset_union_right
  refine i.loadStokes_local md cp (openInside i).measurableSet sdiff_subset ?_
    cj.isClosed.isOpen_compl ?_ (fun _ h => ⟨h.2,fun a => h.1 (subset_closure a)⟩) ?_
  · rw [i.closure_core_eq oi]
    exact subset_union_right
  · exact fun _ h m => disjoint_left.mp i.core_off (nest m) h
  intro Y c _
  rw [core_gauss i oi (nest (subset_closure axis)) ci c,neg_sq]

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
