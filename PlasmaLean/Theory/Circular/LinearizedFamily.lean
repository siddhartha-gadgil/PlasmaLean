/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.LaunchDerivative
public import PlasmaLean.Theory.Circular.Fundamental

/-! # A uniformly bounded variational family for nearby trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {F : ℝ → E → E} {X : E → ℝ → E}

/-- Partial derivative of the time-dependent velocity in its state argument. -/
def spatial (F : ℝ → E → E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  (fderiv ℝ (Function.uncurry F) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)

private theorem bounds
    (smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry F) (t,0)) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      (∀ t ∈ Icc (-T) T, ∀ u ∈ closedBall (0:E) r,
        ∀ v ∈ closedBall (0:E) r, ‖F t u - F t v‖ ≤ K * ‖u-v‖) ∧
      ∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (0:E) r,
        ContDiffAt ℝ 1 (Function.uncurry F) (t,x) ∧ ‖spatial F t x‖ ≤ K := by
  let f := Function.uncurry F
  have c : ContinuousOn (fderiv ℝ f) (Icc (-T) T ×ˢ {(0:E)}) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x = 0 at hx
    subst x
    exact ((smooth t ht).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_singleton).exists_bound_of_continuousOn c
  let K := |M|+1
  have hK : 0 ≤ K := by unfold K; positivity
  let U := {w | ContDiffAt ℝ 1 f w ∧ ‖fderiv ℝ f w‖ ≤ K}
  have sub : Icc (-T) T ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change x = 0 at hx
    subst x
    have h : ‖fderiv ℝ f (t,0)‖ < K :=
      (hM (t,0) ⟨ht,rfl⟩).trans_lt (by unfold K; linarith [le_abs_self M])
    exact mem_interior_iff_mem_nhds.mpr (((smooth t ht).eventually (by simp)).and
      (((smooth t ht).continuousAt_fderiv one_ne_zero).norm.eventually (ge_mem_nhds h)))
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior sub
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  let S := Icc (-T) T ×ˢ closedBall (0:E) r
  have reg : S ⊆ U := fun w hw => interior_subset (h3 ⟨h1 hw.1,hb hw.2⟩)
  refine ⟨r,K,hr,hK,?_,?_⟩
  · intro t ht x hx y hy
    have cv : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
    have h := cv.norm_image_sub_le_of_norm_fderiv_le (f := f) (𝕜 := ℝ)
      (fun _ hw => (reg hw).1.differentiableAt one_ne_zero) (fun _ hw => (reg hw).2)
      (x := (t,y)) (y := (t,x)) ⟨ht,hy⟩ ⟨ht,hx⟩
    simpa only [f,Function.uncurry,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      max_eq_right (norm_nonneg _)] using h
  · intro t ht x hx
    have h := reg (a := (t,x)) ⟨ht,hx⟩
    refine ⟨h.1,ContinuousLinearMap.opNorm_le_bound _ hK (fun y => ?_)⟩
    simpa [spatial,Prod.norm_def] using
      (fderiv ℝ f (t,x)).le_of_opNorm_le h.2 ((0:ℝ),y)

private theorem fundamental_bound {J A : ℝ → E →L[ℝ] E} {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ t ∈ Icc (-T) T, ‖A t‖ ≤ K)
    (dj : ∀ t ∈ Icc (-T) T, HasDerivAt J ((A t).comp (J t)) t)
    (t : ℝ) (ht : t ∈ Icc (-T) T) :
    ‖J t‖ ≤ |gronwallBound 0 K (K*‖J 0‖) T| + ‖J 0‖ + 1 := by
  have h := two_sided (f := fun s => J s - J 0) hK
    (mul_nonneg hK (norm_nonneg (J 0))) (fun s hs => (dj s hs).sub_const (J 0))
    (sub_self _) (fun s hs => by
      rw [← mul_add]
      exact ((A s).opNorm_comp_le _).trans
        (mul_le_mul (bound s hs) (norm_le_norm_sub_add _ _) (norm_nonneg _) hK)) t ht
  exact (norm_le_norm_sub_add _ _).trans (by linarith [le_abs_self (gronwallBound 0 K (K*‖J 0‖) T)])

/-- A common bound for all the nearby fundamental solutions. At the forward
endpoint they give the actual Fréchet derivatives of the solution map. -/
theorem family [CompleteSpace E] (hT : 0 ≤ T)
    (smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry F) (t,0))
    (hs : ∀ᶠ y in 𝓝 (0:E), X y 0 = y ∧ ∀ t ∈ Icc (-T) T, HasDerivAt (X y) (F t (X y t)) t)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 (0:E), ∀ t ∈ Icc (-T) T, ‖X y t‖ < δ) :
    ∃ (J : E → ℝ → E →L[ℝ] E) (M : ℝ), 0 < M ∧ ∀ᶠ y in 𝓝 (0:E),
      J y 0 = ContinuousLinearMap.id ℝ E ∧ HasFDerivAt (fun z => X z T) (J y T) y ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt (J y) ((spatial F t (X y t)).comp (J y t)) t ∧
        ‖J y t‖ ≤ M := by
  obtain ⟨r,K,hr,hK,lip,reg⟩ := bounds smooth
  have good : ∀ᶠ y in 𝓝 (0:E), X y 0 = y ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X y) (F t (X y t)) t ∧ ‖X y t‖ < r/2 := by
    filter_upwards [hs,small _ (half_pos hr)] with y hy h
    exact ⟨hy.1,fun t ht => ⟨hy.2 t ht,h t ht⟩⟩
  let M := |gronwallBound 0 K (K*‖ContinuousLinearMap.id ℝ E‖) T| +
    ‖ContinuousLinearMap.id ℝ E‖ + 1
  have ex : ∀ᶠ y in 𝓝 (0:E), ∃ J : ℝ → E →L[ℝ] E, J 0 = ContinuousLinearMap.id ℝ E ∧
      HasFDerivAt (fun z => X z T) (J T) y ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt J ((spatial F t (X y t)).comp (J t)) t ∧ ‖J t‖ ≤ M := by
    filter_upwards [eventually_eventually_nhds.mpr good] with y gy
    have hy := gy.self_of_nhds
    have sm (t : ℝ) (ht : t ∈ Icc (-T) T) := reg t ht (X y t)
      (by rw [Metric.mem_closedBall,dist_zero_right]; linarith [(hy.2 t ht).2])
    have ca : ContinuousOn (fun t => spatial F t (X y t)) (Icc (-T) T) := by
      intro t ht
      have c : ContinuousAt (fun s => (s,X y s)) t :=
        continuousAt_id.prodMk (hy.2 t ht).1.continuousAt
      have a := ((sm t ht).1.continuousAt_fderiv one_ne_zero).comp
        (f := fun s => (s,X y s)) (x := t) c
      exact (a.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ E))).continuousWithinAt
    obtain ⟨J,hj,dj⟩ := fundamental hT ca
    refine ⟨J,hj,?_,fun t ht => ⟨dj t ht,?_⟩⟩
    · apply launch_derivative hT hr hK lip gy (fun t ht => (sm t ht).1) hj
        _ (fun t ht => (dj t ht).continuousAt.continuousWithinAt)
      intro t ht x
      simpa [spatial] using (dj t ht).clm_apply (hasDerivAt_const t x)
    · simpa only [hj,M] using fundamental_bound (A := fun t => spatial F t (X y t))
        hK (fun s hs => (sm s hs).2) dj t ht
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp ex
  choose! J hJ using h
  exact ⟨J,M,by unfold M; positivity,eventually_iff_exists_mem.mpr ⟨s,hs,hJ⟩⟩

end PlasmaLean.Circular.FlowVariation
