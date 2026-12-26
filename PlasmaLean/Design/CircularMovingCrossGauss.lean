/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothArea

/-! # Gauss estimate for one coordinate of a transverse vector lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace

variable {D U : Set Space} {u : Space → ℝ}

private theorem eval_inner {μ : Measure Space} {v w : Space → Space}
    (mv : MemLp v 2 μ) (mw : MemLp w 2 μ) :
    ⟪mv.toLp v, mw.toLp w⟫ = ∫ x, ⟪v x,w x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mv.coeFn_toLp,mw.coeFn_toLp] with x hx hy
  rw [hx,hy]

open CurvedFace

/-- A classical harmonic side is curl-free at all interior points of its domain. -/
theorem HarmonicSide.curl_interior (a : HarmonicSide D) {x : Space} (hx : x ∈ interior D) :
    fieldCurl a.Y x = 0 := by
  have hx' := mem_interior_iff_mem_nhds.mp hx
  have eq : a.Y =ᶠ[𝓝 x] gradient a.u := by
    filter_upwards [hx'] with y hy
    exact ext_inner_right ℝ fun v => (a.grad y hy v).symm.trans inner_gradient_left.symm
  have c : ContDiffAt ℝ 2 a.u x := by
    rw [show (2 : WithTop ℕ∞) = (↑(1 : ℕ) + 1) by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨innerSL ℝ ∘ a.Y,⟨D,hx',?_⟩,(innerSL ℝ).contDiff.contDiffAt.comp x a.cy.contDiffAt⟩
    intro y hy
    have e : fderiv ℝ a.u y = innerSL ℝ (a.Y y) := ContinuousLinearMap.ext (a.grad y hy)
    rw [Function.comp_apply,← e]
    exact (a.cu.differentiable one_ne_zero y).hasFDerivAt
  rw [fieldCurl,eq.fderiv_eq]
  exact QSLinear.curlOp_fderiv_gradient c

/-- Bound the integral of one transverse product divergence on an arbitrary
subdomain. Only almost every point must lie in the harmonic interior. -/
theorem cross_gauss (a : HarmonicSide D) (sub : ∀ᵐ x ∂volume.restrict U, x ∈ interior D)
    (ma : MemLp a.Y 2 (volume.restrict U)) {f : Space → ℝ} (cf : ContDiff ℝ 2 f)
    (kf : HasCompactSupport f) (e : Space) (unit : ‖e‖ = 1) :
    (∫ x in U, fieldDiv (fun y => f y • cross (a.Y y) e) x)^2 ≤
      dirichlet f * ∫ x in U, ‖a.Y x‖^2 := by
  let W := fun y => cross (a.Y y) e
  have cw : ContDiff ℝ 1 W := (crossBilinear.contDiff.comp a.cy).clm_apply contDiff_const
  have c := cf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have low (x) : ‖W x‖ ≤ ‖a.Y x‖ := by simpa [unit] using norm_cross_le (a.Y x) e
  have mw : MemLp W 2 (volume.restrict U) :=
    ma.mono cw.continuous.aestronglyMeasurable (Eventually.of_forall low)
  have mf := test_gradient_mem U cf kf
  have eq : (∫ x in U, fieldDiv (fun y => f y • cross (a.Y y) e) x) =
      ⟪mf.toLp _, mw.toLp _⟫ := by
    rw [eval_inner]
    apply integral_congr_ae
    filter_upwards [sub] with x hx
    have d : fieldDiv W x = 0 := by
      apply cross_div_zero (a.cy.differentiable one_ne_zero x) (differentiableAt_const e)
        (a.curl_interior hx)
      simp [fieldCurl,curlOp]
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

private theorem cross_cont (a : HarmonicSide D) {f : Space → ℝ} (cf : ContDiff ℝ 2 f)
    (e : Space) : ContDiff ℝ 1 (fun y => f y • cross (a.Y y) e) :=
  (cf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul
    ((crossBilinear.contDiff.comp a.cy).clm_apply contDiff_const)

private theorem side_mem (a : HarmonicSide D) {K : Set Space} (ck : IsCompact K)
    (sub : U ⊆ K) : MemLp a.Y 2 (volume.restrict U) :=
  (memLp_two_iff_integrable_sq_norm a.cy.continuous.aestronglyMeasurable).2
    ((a.cy.continuous.norm.pow 2).continuousOn.integrableOn_compact ck |>.mono_set sub)

private theorem open_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

private theorem ae_exterior (i : CurvedFace) (oi : i.Outward (core i.R i.z)) :
    ∀ᵐ x ∂volume, x ∈ (core i.R i.z)ᶜ → x ∈ interior (core i.R i.z)ᶜ := by
  have null : ∀ᵐ x ∂volume, x ∉ range i.toTestFace.map := by
    rw [ae_iff]
    simp only [not_not]
    exact i.torus_null
  filter_upwards [null] with x hx
  rw [interior_compl,i.closure_core_eq oi]
  exact fun m h => h.elim m hx

/-- Core boundary work for one lifted coordinate. -/
theorem core_cross_gauss (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (closure (core i.R i.z)))
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    (e : Space) (unit : ‖e‖ = 1) :
    (∫ q, flux i (fun y => f y • cross (a.Y y) e) q ∂cellMeasure)^2 ≤
      dirichlet f * ∫ x in core i.R i.z, ‖a.Y x‖^2 := by
  have sub : ∀ᵐ x ∂volume.restrict (core i.R i.z), x ∈ interior (closure (core i.R i.z)) := by
    filter_upwards [ae_restrict_mem (open_core i).measurableSet] with x hx
    exact interior_maximal subset_closure (open_core i) hx
  have h := cross_gauss a sub (side_mem a ci subset_closure) cf kf e unit
  rw [core_gauss i oi axis ci (cross_cont a cf e),neg_sq] at h
  exact h

/-- Exterior boundary work for one lifted coordinate. -/
theorem exterior_cross_gauss (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    (e : Space) (unit : ‖e‖ = 1) :
    (∫ q, flux i (fun y => f y • cross (a.Y y) e) q ∂cellMeasure)^2 ≤
      dirichlet f * ∫ x in (core i.R i.z)ᶜ, ‖a.Y x‖^2 := by
  have sub : ∀ᵐ x ∂volume.restrict (core i.R i.z)ᶜ, x ∈ interior (core i.R i.z)ᶜ := by
    filter_upwards [ae_restrict_mem (open_core i).measurableSet.compl,
      ae_restrict_of_ae (ae_exterior i oi)] with x hx h
    exact h hx
  have h := cross_gauss a sub ma cf kf e unit
  rw [exterior_gauss i oi axis ci (cross_cont a cf e) kf.smul_right] at h
  exact h

/-- The inner minus outer work on the shell with both normals pointing inwards. -/
theorem shell_cross_gauss (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : HarmonicSide (closure (core o.R o.z) \ core i.R i.z))
    {f : Space → ℝ} (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    (e : Space) (unit : ‖e‖ = 1) :
    ((∫ q, flux i (fun y => f y • cross (a.Y y) e) q ∂cellMeasure) -
      (∫ q, flux o (fun y => f y • cross (a.Y y) e) q ∂cellMeasure))^2 ≤
      dirichlet f * ∫ x in core o.R o.z \ core i.R i.z, ‖a.Y x‖^2 := by
  have sub : ∀ᵐ x ∂volume.restrict (core o.R o.z \ core i.R i.z),
      x ∈ interior (closure (core o.R o.z) \ core i.R i.z) := by
    filter_upwards [ae_restrict_mem ((open_core o).measurableSet.diff (open_core i).measurableSet),
      ae_restrict_of_ae (ae_exterior i oi)] with x hx h
    rw [sdiff_eq,interior_inter]
    exact ⟨interior_maximal subset_closure (open_core o) hx.1,h hx.2⟩
  have h := cross_gauss a sub (side_mem a co (fun _ m => subset_closure m.1)) cf kf e unit
  rw [shell_gauss i o oi oo ci co axis nest (cross_cont a cf e)] at h
  exact h

end PlasmaLean.Circular.CoilControl.SmoothBoundary
