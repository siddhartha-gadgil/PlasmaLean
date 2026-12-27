/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallSlide
public import PlasmaLean.Design.CircularWallPushField

/-! # Finite slide conservation on the realized plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallPath

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)


variable {L : Space → Space} {P : ℝ × Space → Space}

private def work (P : ℝ × Space → Space) (L : Space → Space) (p : ℝ × Space) :=
  ⟪L (P p), fderiv ℝ P p (0,L p.2)⟫

private def potential (P : ℝ × Space → Space) (L : Space → Space) (p : ℝ × Space) :=
  ⟪L (P p), fderiv ℝ P p (1,0)⟫

private theorem work_reg (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) :
    ContDiff ℝ 1 (work P L) ∧ ContDiff ℝ 1 (potential P L) := by
  have r := a.comp (c.of_le (show 1 ≤ (2 : ℕ∞ω) by norm_num))
  have b := c.fderiv_right (show 1+1 ≤ (2 : ℕ∞ω) by norm_num)
  exact ⟨r.inner ℝ (b.clm_apply (contDiff_const.prodMk (a.comp contDiff_snd))),
    r.inner ℝ (b.clm_apply contDiff_const)⟩

private theorem rate (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (p : ℝ × Space)
    (z : fieldCurl L (P p) = 0) :
    fderiv ℝ (work P L) p (1,0) =
    fderiv ℝ (potential P L) p (0,L p.2) := by
  have dp := c.differentiable (by norm_num) p
  have dl := a.differentiable one_ne_zero
  have dd := (c.fderiv_right (show 1+1 ≤ (2 : ℕ∞ω) by norm_num)).differentiable one_ne_zero p
  have dr : DifferentiableAt ℝ (fun q : ℝ × Space => ((0:ℝ), L q.2)) p :=
    (differentiableAt_const _).prodMk ((dl _).comp p differentiableAt_snd)
  have dv : fderiv ℝ (fun q : ℝ × Space => ((0:ℝ), L q.2)) p (1,0) = 0 := by
    erw [((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p).prodMk
      ((dl _).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ)))).fderiv]
    simp
  have dh := (dl _).comp p dp
  unfold work potential
  erw [fderiv_inner_apply ℝ dh (dd.clm_apply dr),
    fderiv_inner_apply ℝ dh (dd.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply dd dr, fderiv_clm_apply dd (differentiableAt_const _),
    fderiv_comp p (dl _) dp]
  simp [dv]
  rw [inner_apply_symm_of_curlOp_eq_zero z,(c.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]


private theorem time_rate {g : ℝ × Space → ℝ} (c : ContDiff ℝ 1 g)
    (t : ℝ) (md : MeasurableSet D) (cp : IsCompact (closure D)) :
    HasDerivAt (fun s => ∫ x in D, g (s,x)) (∫ x in D, fderiv ℝ g (t,x) (1,0)) t := by
  let b := fun s x => fderiv ℝ g (s,x) (1,0)
  have cb : Continuous (Function.uncurry b) :=
    (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ct (s : ℝ) : Continuous (fun x => g (s,x)) :=
    c.continuous.comp (continuous_const.prodMk continuous_id)
  have dc : Continuous (b t) := cb.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod cp).exists_bound_of_continuousOn
    cb.continuousOn
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure) cp.measure_lt_top⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D)
    (F := fun s x => g (s,x)) (F' := b) (bound := fun _ => M)
    (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (Eventually.of_forall fun s => (ct s).aestronglyMeasurable)
    ((ct t).continuousOn.integrableOn_compact cp |>.mono_set subset_closure)
    dc.aestronglyMeasurable
    ((ae_restrict_mem md).mono fun x hx s hs => bound (s,x) ⟨hs,subset_closure hx⟩)
    (integrable_const M) (Eventually.of_forall fun x s _ => ?_)).2
  exact ((c.differentiable one_ne_zero (s,x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)))

include u in
private theorem work_zero (a : ContDiff ℝ 1 L)
    (e : ∀ x ∈ closure (core v.R v.z), L =ᶠ[𝓝 x] v.F)
    (c : ContDiff ℝ 2 P) (t : ℝ)
    (m : ∀ x ∈ core v.R v.z, P (t,x) ∈ core v.R v.z) :
    HasDerivAt (fun s => ∫ x in core v.R v.z, work P L (s,x)) 0 t := by
  let f := fun x => potential P L (t,x)
  have cf : ContDiff ℝ 1 f := (work_reg c a).2.comp (contDiff_const.prodMk contDiff_id)
  have cs := cf.smul a
  have ts : Slide i Ψ (fun x => f x • L x) := by
    intro z
    have h : movedPoint Ψ i z ∈ closure (core v.R v.z) := by
      rw [← u.inner,← Ψ.image_closure,i.closure_core_eq u.ref.oi]
      exact mem_image_of_mem _ (Or.inr (mem_range_self z))
    rw [real_inner_smul_left,(e _ h).self_of_nhds,u.first,v.trace₁,
      u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₁ z),mul_zero]
  have d := time_rate (work_reg c a).1 t v.dom.oi.measurableSet v.dom.ci
  convert d using 1
  rw [← slide_div u cs ts]
  apply setIntegral_congr_fun v.dom.oi.measurableSet
  intro x hx
  have z : fieldCurl L (P (t,x)) = 0 := by
    rw [fieldCurl,(e _ (subset_closure (m _ hx))).fderiv_eq]
    exact v.coreVac.curl_eq_zero _ (m _ hx)
  have div : fieldDiv L x = 0 := by
    rw [fieldDiv,(e _ (subset_closure hx)).fderiv_eq]
    exact v.coreVac.div_eq_zero _ hx
  change fieldDiv (fun y => f y • L y) x = fderiv ℝ (work P L) (t,x) (1,0)
  erw [rate c a _ z,fieldDiv_smul (cf.differentiable one_ne_zero x)
    (a.differentiable one_ne_zero x),div,mul_zero,add_zero,QSRank.along]
  exact congrArg (fun g : Space →L[ℝ] ℝ => g (L x))
    ((((work_reg c a).2.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv)


variable {Φ : ℝ → Space ≃ₜ Space}

private theorem work_pull (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (e : ∀ x ∈ closure (core v.R v.z), L =ᶠ[𝓝 x] v.F)
    (t : ℝ) (m : Φ t '' core v.R v.z = core v.R v.z)
    (pos : ∀ x ∈ closure (core v.R v.z), 0 < (fderiv ℝ (Φ t) x).det) :
    (∫ x in core v.R v.z, ⟪v.F x,pushField (Φ t) v.F x⟫) =
      ∫ x in core v.R v.z, work (fun p : ℝ × Space => Φ p.1 p.2) L (t,x) := by
  let P := fun p : ℝ × Space => Φ p.1 p.2
  have dt (x : Space) : HasFDerivAt (Φ t)
      ((fderiv ℝ P (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    ((c.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have d (x : Space) (_ : x ∈ core v.R v.z) :=
    (dt x).differentiableAt.hasFDerivAt.hasFDerivWithinAt (s := core v.R v.z)
  conv_lhs => rw [← m]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume v.dom.oi.measurableSet d
    (Φ t).injective.injOn]
  apply setIntegral_congr_fun v.dom.oi.measurableSet
  intro x hx
  have h : Φ t x ∈ core v.R v.z := m ▸ mem_image_of_mem (Φ t) hx
  change |(fderiv ℝ (Φ t) x).det| • ⟪v.F (Φ t x), pushField (Φ t) v.F (Φ t x)⟫ =
    ⟪L (Φ t x), fderiv ℝ P (t,x) (0,L x)⟫
  rw [smul_eq_mul,← real_inner_smul_right,push_law v.F
    (fun y hy => (pos y (subset_closure hy)).ne') x hx,(dt x).fderiv,
    (e _ (subset_closure h)).self_of_nhds,(e _ (subset_closure hx)).self_of_nhds]
  rfl

theorem advect_mass {T : Space ≃ₜ Space} (c : ContDiff ℝ 1 T) (m : T '' D = D)
    (md : MeasurableSet D) (pos : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) :
    (∫ x in D, (fderiv ℝ T (T.symm x)).det⁻¹) = ∫ _ in D, (1:ℝ) := by
  have d (x : Space) (_ : x ∈ D) :=
    (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt (s := D)
  conv_lhs => rw [← m]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md d T.injective.injOn]
  apply setIntegral_congr_fun md
  intro x hx
  have h := pos x (subset_closure hx)
  simp [abs_of_pos h,h.ne']


include u in
/-- Flux pairing and particle number are conserved along a slide. Only the
original open core needs to satisfy the vacuum equations. -/
theorem advect (start : Φ 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (inv : ∀ᶠ t in 𝓝 (0:ℝ), Φ t '' core v.R v.z = core v.R v.z ∧
      ∀ x ∈ closure (core v.R v.z), 0 < (fderiv ℝ (Φ t) x).det) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      (∫ x in core v.R v.z, ⟪v.F x,pushField (Φ t) v.F x⟫) =
        (∫ x in core v.R v.z, ‖v.F x‖^2) ∧
      (∫ x in core v.R v.z, (fderiv ℝ (Φ t) ((Φ t).symm x)).det⁻¹) =
        ∫ _ in core v.R v.z, (1:ℝ) := by
  obtain ⟨L,cl,_,e⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num) v.coreVac.contDiffOn
  let P := fun p : ℝ × Space => Φ p.1 p.2
  let g := fun t => ∫ x in core v.R v.z, work P L (t,x)
  obtain ⟨a,b,hab,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp inv
  have d (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g 0 t := by
    apply work_zero u cl e c
    intro x hx
    exact (sub ht).1 ▸ mem_image_of_mem (Φ t) hx
  have eq (t : ℝ) (ht : t ∈ Ioo a b) : g t = g 0 := by
    refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
      (fun s hs => (d s hs).differentiableAt.differentiableWithinAt) ?_ ht hab
    intro s hs
    rw [fderivWithin_of_isOpen isOpen_Ioo hs,(d s hs).hasFDerivAt.fderiv]
    simp
  filter_upwards [Ioo_mem_nhds hab.1 hab.2] with t ht
  have ct : ContDiff ℝ 1 (Φ t) :=
    (c.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  refine ⟨?_,advect_mass ct (sub ht).1 v.dom.oi.measurableSet (sub ht).2⟩
  rw [work_pull c e t (sub ht).1 (sub ht).2]
  change g t = _
  rw [eq t ht]
  change (∫ x in core v.R v.z, work P L (0,x)) = _
  unfold P
  rw [← work_pull c e 0 (sub hab).1 (sub hab).2,start]
  simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
