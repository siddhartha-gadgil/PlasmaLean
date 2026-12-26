/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLoadRiesz
public import PlasmaLean.Design.CircularMovingEnergyGradientMollify
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Recovering classical potentials on arbitrary open subsets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped RealInnerProductSpace Convolution

open Vacuum Fields.QSRank
open Metric

open scoped ContDiff



private theorem mollified_test {D U : Set Space} (sub : D ⊆ U) (v : gradientSpace U)
    {W : Space → Space} (eq : ⇑v.val =ᵐ[volume.restrict D] W)
    (b : ContDiffBump (0 : Space)) {r : ℝ} (pr : 0 < r) :
    ∃ g : Space → ℝ, Differentiable ℝ g ∧
    ∀ x : Space, ball x b.rOut ⊆ D → ∀ ε : ℝ,
      (∀ y ∈ ball x b.rOut, dist (W x) (W y) ≤ ε) →
      dist (fderiv ℝ g x) (innerSL ℝ (W x)) ≤ ε + 2*r := by
  obtain ⟨C,hC⟩ := (b.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
    b.continuous_normed
  have pc : 0 < C+1 := by linarith [norm_nonneg (b.normed volume 0), hC 0]
  let A := (C+1)/r
  have pa : 0 < A := div_pos pc pr
  obtain ⟨f,hf⟩ := (testMap_dense U).exists_dist_lt v (Real.sqrt_pos_of_pos (div_pos pr pa))
  rw [dist_eq_norm,Real.lt_sqrt (norm_nonneg _),lt_div_iff₀ pa] at hf
  let E := v.val - (testVector U f).val
  have ie := L2.integrable_inner (𝕜 := ℝ) E E
  have bd : A * (∫ y in D, ⟪E y,E y⟫) ≤ r := by
    refine (mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono_set _ sub)
      (Eventually.of_forall fun _ => real_inner_self_nonneg) ie) pa.le).trans ?_
    rw [← L2.inner_def,real_inner_self_eq_norm_sq,mul_comm]
    exact hf.le
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let g := b.normed volume ⋆[L,volume] f.val
  obtain ⟨cf,kf⟩ := test_regularity f
  have der := kf.hasFDerivAt_convolution_right L
    ((b.continuous_normed (μ := volume)).locallyIntegrable (μ := volume)) (cf.of_le (show 1 ≤ 2 by norm_num))
  refine ⟨g,fun x => (der x).differentiableAt,fun x hx ε hw => ?_⟩
  let κ := fun y => b.normed volume (x-y)
  have ins (y) (ny : κ y ≠ 0) : y ∈ ball x b.rOut := by
    have h : x-y ∈ Function.support (b.normed volume) := ny
    rwa [b.support_normed_eq,mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at h
  have off (y) (hy : y ∉ D) : κ y = 0 := by
    by_contra ny
    exact hy (hx (ins y ny))
  have mass : ∫ y in D, κ y = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero off]
    exact (integral_sub_left_eq_self _ volume x).trans b.integral_normed
  have ik : Integrable κ (volume.restrict D) :=
    (b.integrable_normed.comp_sub_left x).integrableOn
  have idf : Integrable (fun y => κ y • fderiv ℝ f.val y) (volume.restrict D) :=
    ((b.continuous_normed.comp (continuous_const.sub continuous_id)).smul
      (cf.continuous_fderiv (by norm_num))).integrable_of_hasCompactSupport
        (kf.fderiv ℝ).smul_left |>.integrableOn
  let T := innerSL ℝ (W x)
  have e : fderiv ℝ g x - T = ∫ y in D, κ y • (fderiv ℝ f.val y - T) := by
    simp only [smul_sub]
    rw [integral_sub idf (ik.smul_const T),integral_smul_const,mass,one_smul,
      (der x).fderiv,convolution_eq_swap]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => show κ y • fderiv ℝ f.val y = 0 by rw [off y hy,zero_smul])).symm
  rw [dist_eq_norm,e]
  have ie' := ie.mono_measure (Measure.restrict_mono_set _ sub)
  refine (norm_integral_le_of_norm_le ((ik.mul_const (ε+r)).add (ie'.const_mul A)) ?_).trans ?_
  · filter_upwards [eq,ae_mono (Measure.restrict_mono_set _ sub) (testVector_ae U f),
      ae_mono (Measure.restrict_mono_set _ sub) (Lp.coeFn_sub v.val (testVector U f).val)]
      with y ey ty sy
    change ‖κ y • (fderiv ℝ f.val y - T)‖ ≤ κ y * (ε+r) + A * ⟪E y,E y⟫
    rw [real_inner_self_eq_norm_sq]
    by_cases ny : κ y = 0
    · rw [ny,zero_smul,norm_zero,zero_mul,zero_add]
      positivity
    have ky : 0 ≤ κ y := b.nonneg_normed _
    have cy : κ y ≤ A*r := by
      have hc := hC (x-y)
      change ‖κ y‖ ≤ C at hc
      rw [Real.norm_eq_abs,abs_of_nonneg ky] at hc
      unfold A
      rw [div_mul_cancel₀ _ pr.ne']
      linarith
    have d : ‖fderiv ℝ f.val y - T‖ ≤ ‖E y‖ + ε := by
      have gt : fderiv ℝ f.val y = InnerProductSpace.toDual ℝ Space (gradient f.val y) :=
        ContinuousLinearMap.ext fun _ => inner_gradient_left.symm
      rw [gt]
      change ‖InnerProductSpace.toDual ℝ Space _ - InnerProductSpace.toDual ℝ Space _‖ ≤ _
      rw [← map_sub,LinearIsometryEquiv.norm_map]
      have ee : E y = W y - gradient f.val y := by
        change E y = v.val y - (testVector U f).val y at sy
        rwa [ey,ty] at sy
      rw [ee,norm_sub_rev (W y),← dist_eq_norm,← dist_eq_norm]
      exact (dist_triangle _ (W y) _).trans (add_le_add le_rfl (by
        rw [dist_comm]; exact hw _ (ins y ny)))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ky]
    refine (mul_le_mul_of_nonneg_left d ky).trans ?_
    by_cases le : ‖E y‖ ≤ r
    · nlinarith [mul_nonneg pa.le (sq_nonneg ‖E y‖)]
    · have := mul_le_mul_of_nonneg_right cy (norm_nonneg (E y))
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge le) (mul_nonneg pa.le (norm_nonneg (E y)))]
  · simp only [Pi.add_apply]
    rw [integral_add (ik.mul_const (ε+r)) (ie'.const_mul A),integral_mul_const,
      integral_const_mul,mass]
    linarith


private theorem local_limit_potential {D : Set Space} (op : IsOpen D)
    {T : Space → Space →L[ℝ] ℝ} {f : ℕ → Space → ℝ}
    (df : ∀ n, Differentiable ℝ (f n))
    (lim : ∀ x ∈ D, ∃ r > 0, ball x r ⊆ D ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (f n)) T atTop (ball x r)) :
    ∃ u : Space → ℝ, ∀ x ∈ D, HasFDerivAt u (T x) x := by
  classical
  let base (K : Set Space) := if h : K.Nonempty then h.some else (0 : Space)
  let F (n : ℕ) (x : Space) := f n x - f n (base (connectedComponentIn D x))
  have dF (n x) (hx : x ∈ D) : HasFDerivAt (F n) (fderiv ℝ (f n) x) x := by
    apply (((df n x).hasFDerivAt).sub_const
      (f n (base (connectedComponentIn D x)))).congr_of_eventuallyEq
    filter_upwards [op.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with y hy
    unfold F
    rw [← connectedComponentIn_eq hy]
  let G := {x | x ∈ D ∧ CauchySeq (fun n => F n x)}
  have prop (x) (hx : x ∈ D) : ∃ r > 0,
      ∀ y ∈ ball x r, y ∈ G → ball x r ⊆ G := by
    obtain ⟨r,pr,sub,lim'⟩ := lim x hx
    refine ⟨r,pr,fun y hy gy z hz => ⟨sub hz,?_⟩⟩
    exact cauchy_map_of_uniformCauchySeqOn_fderiv isOpen_ball
      (isConnected_ball pr).isPreconnected lim'.uniformCauchySeqOn
      (f := F) (fun n w hw => dF n w (sub hw)) hy hz gy.2
  have og : IsOpen G := Metric.isOpen_iff.mpr fun x hx => by
    obtain ⟨r,pr,h⟩ := prop x hx.1
    exact ⟨r,pr,h x (mem_ball_self pr) hx⟩
  have cg : closure G ∩ D ⊆ G := by
    rintro x ⟨hx,dx⟩
    obtain ⟨r,pr,h⟩ := prop x dx
    obtain ⟨y,gy,hy⟩ := Metric.mem_closure_iff.mp hx r pr
    exact h y (mem_ball'.mpr hy) gy (mem_ball_self pr)
  have good (x) (hx : x ∈ D) : x ∈ G := by
    let K := connectedComponentIn D x
    have xk : x ∈ K := mem_connectedComponentIn hx
    have bk : base K ∈ K := by
      have h : K.Nonempty := ⟨x,xk⟩
      simpa only [base,dite_eq_left h] using h.some_mem
    have bg : base K ∈ G := by
      refine ⟨connectedComponentIn_subset _ _ bk,?_⟩
      have e : (fun n => F n (base K)) = fun _ => (0 : ℝ) := by
        funext n
        unfold F
        rw [← connectedComponentIn_eq bk,sub_self]
      rw [e]
      exact tendsto_const_nhds.cauchySeq
    exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset og
      ⟨_,bk,bg⟩ (fun _ h => cg ⟨h.1,connectedComponentIn_subset _ _ h.2⟩) xk
  refine ⟨fun x => limUnder atTop fun n => F n x,fun x hx => ?_⟩
  obtain ⟨r,pr,sub,lim'⟩ := lim x hx
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball lim'
    (f := F) (fun n w hw => dF n w (sub hw))
    (fun y hy => (good y (sub hy)).2.tendsto_limUnder) (mem_ball_self pr)

/-- The exact-gradient subspace has no periods on any open region admitting
a continuous representative. No assumption on the topology of that region is needed. -/
theorem gradient_potential {D U : Set Space} (op : IsOpen D) (sub : D ⊆ U)
    {v : gradientSpace U} {W : Space → Space} (c : ContinuousOn W D)
    (eq : ⇑v.val =ᵐ[volume.restrict D] W) :
    ∃ u : Space → ℝ, ∀ x ∈ D, HasFDerivAt u (innerSL ℝ (W x)) x := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pr (n) : 0 < r n := by unfold r; positivity
  have tr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨r n / 2,r n,half_pos (pr n),half_lt_self (pr n)⟩
  choose g dg hg using fun n => mollified_test sub v eq (b n) (pr n)
  refine local_limit_potential op (T := fun x => innerSL ℝ (W x)) dg ?_
  intro x hx
  obtain ⟨d,pd,inc⟩ := Metric.isOpen_iff.mp op x hx
  have sub' : closedBall x (d/2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self pd)).trans inc
  refine ⟨d/4,by positivity,(ball_subset_ball (by linarith)).trans inc,?_⟩
  have uc := (isCompact_closedBall x (d/2)).uniformContinuousOn_of_continuous (c.mono sub')
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε pe => ?_
  obtain ⟨δ,pδ,hδ⟩ := Metric.uniformContinuousOn_iff.mp uc (ε/2) (half_pos pe)
  filter_upwards [tr.eventually (gt_mem_nhds pδ),
    tr.eventually (gt_mem_nhds (show 0 < d/4 by positivity)),
    tr.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n nd nx ne
  intro y hy
  have by' : ball y (r n) ⊆ closedBall x (d/2) :=
    (ball_subset_ball' (by linarith [mem_ball.mp hy] : r n + dist y x ≤ d/2)).trans
      ball_subset_closedBall
  rw [dist_comm]
  refine (hg n y (by'.trans sub') (ε/2) ?_).trans_lt (by linarith)
  intro z hz
  exact (hδ y (by' (mem_ball_self (pr n))) z (by' hz)
    (by rw [dist_comm]; exact (mem_ball.mp hz).trans nd)).le

end PlasmaLean.Circular.Construction.Flow.Persist
