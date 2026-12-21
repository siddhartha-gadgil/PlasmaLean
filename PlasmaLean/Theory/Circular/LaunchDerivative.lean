/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.FlowVariation
public import PlasmaLean.Theory.Circular.UniformDefect

/-! # Differentiating the return at arbitrary nearby launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open Set Filter Real Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem first_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {S : Set E} (compact : IsCompact S)
    (smooth : ∀ z ∈ S, ContDiffAt ℝ 1 f z) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, ∀ x : E, ‖x‖ < δ →
      ‖f (z+x) - f z - fderiv ℝ f z x‖ ≤ η * ‖x‖ := by
  let D := fderiv ℝ f
  let U := {p : E × E | DifferentiableAt ℝ f (p.1+p.2) ∧ ‖D (p.1+p.2) - D p.1‖ ≤ η}
  have hu : S ×ˢ {(0:E)} ⊆ interior U := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change x = 0 at hx
    subst x
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt (fun p : E × E => p.1 + p.2) (z,0) := by fun_prop
    have h0 : ContDiffAt ℝ 1 f (z+0) := by simpa using smooth z hz
    have c1 := (h0.continuousAt_fderiv one_ne_zero).comp
      (f := fun p : E × E => p.1 + p.2) (x := (z,0)) c
    have c2 := ((smooth z hz).continuousAt_fderiv one_ne_zero).comp
      (f := Prod.fst) (x := (z,(0:E))) continuous_fst.continuousAt
    have ev := (c1.sub c2).norm.eventually (ge_mem_nhds (by simpa using hη))
    change ∀ᶠ p in 𝓝 (z,(0:E)), p ∈ U
    filter_upwards [c.tendsto.eventually (h0.eventually (by simp)),ev] with p hp hp1
    exact ⟨hp.differentiableAt one_ne_zero,hp1⟩
  obtain ⟨u,v,_,hv,h1,h2,h3⟩ := generalized_tube_lemma compact isCompact_singleton
    isOpen_interior hu
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h2 (mem_singleton _)))
  refine ⟨δ,hδ,?_⟩
  intro z hz x hx
  have hp (y) (hy : y ∈ ball z δ) : DifferentiableAt ℝ f y ∧ ‖D y - D z‖ ≤ η := by
    have hh : y-z ∈ ball (0:E) δ := by simpa [mem_ball,dist_eq_norm] using hy
    have hm := interior_subset (h3 (show (z,y-z) ∈ u ×ˢ v from ⟨h1 hz,hd hh⟩))
    simpa [U] using hm
  have e := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hp y hy).1) (fun y hy => (hp y hy).2)
    (mem_ball_self hδ) (show z+x ∈ ball z δ by simpa [mem_ball,dist_eq_norm] using hx)
  simpa [D] using e

variable {T r K : ℝ} {F : ℝ → E → E} {X : E → ℝ → E} {z : E}

theorem launch_derivative_at (hT : 0 ≤ T) (hr : 0 < r) (hK : 0 ≤ K)
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ closedBall (0:E) r,
      ∀ v ∈ closedBall (0:E) r, ‖F t u - F t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ y in 𝓝 z, X y 0 = y ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X y) (F t (X y t)) t ∧ ‖X y t‖ < r/2)
    (smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry F) (t,X z t))
    {J : ℝ → E →L[ℝ] E} (h0 : J 0 = ContinuousLinearMap.id ℝ E)
    (dJ : ∀ t ∈ Icc (-T) T, ∀ x, HasDerivAt (fun s => J s x)
      (fderiv ℝ (Function.uncurry F) (t,X z t) (0,J t x)) t)
    (cj : ContinuousOn J (Icc (-T) T)) (s : ℝ) (hs₀ : s ∈ Icc (-T) T) :
    HasFDerivAt (fun y => X y s) (J s) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M := gronwallBound 0 K 1 T
  have hm : 0 ≤ M := by
    unfold M
    have he := gronwallBound_mono (δ := 0) (ε := 1) le_rfl zero_le_one hK hT
    simpa only [gronwallBound_x0] using he
  let η := c / (M+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cj
  let N := |B|+1
  have hn : 0 < N := by unfold N; positivity
  have hz := hs.self_of_nhds
  let P := fun t => (t,X z t)
  have cp : ContinuousOn P (Icc (-T) T) := continuousOn_id.prodMk
    (fun t ht => (hz.2 t ht).1.continuousAt.continuousWithinAt)
  obtain ⟨δ,hδ,hb⟩ := first_bound (f := Function.uncurry F)
    (isCompact_Icc.image_of_continuousOn cp)
    (by rintro _ ⟨t,ht,rfl⟩; exact smooth t ht) (div_pos hη hn)
  have lim : Tendsto (fun x => z+x) (𝓝 (0:E)) (𝓝 z) := by
    simpa using (show Continuous (fun x : E => z+x) by fun_prop).tendsto 0
  have sm : ∀ᶠ x in 𝓝 (0:E), N*‖x‖ < min δ (r/2) :=
    (continuous_const.mul continuous_id.norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using lt_min hδ (half_pos hr)))
  filter_upwards [lim.eventually hs,sm] with x hx he
  let U := fun t => X (z+x) t - X z t - J t x
  let V := fun t => F t (X (z+x) t) - F t (X z t) -
    fderiv ℝ (Function.uncurry F) (t,X z t) (0,J t x)
  have du : ∀ t ∈ Icc (-T) T, HasDerivAt U (V t) t :=
    fun t ht => (((hx.2 t ht).1).sub (hz.2 t ht).1).sub (dJ t ht x)
  have init : U 0 = 0 := by simp [U,hx.1,hz.1,h0]
  have bound (t) (ht : t ∈ Icc (-T) T) : ‖V t‖ ≤ K*‖U t‖ + η*‖x‖ := by
    have hJ : ‖J t x‖ ≤ N*‖x‖ := (J t).le_of_opNorm_le
      ((hB t ht).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) _
    have l := lip t ht _ (show X (z+x) t ∈ closedBall (0:E) r by
      rw [mem_closedBall,dist_zero_right]; linarith [(hx.2 t ht).2])
      _ (show X z t + J t x ∈ closedBall (0:E) r by
        rw [mem_closedBall,dist_zero_right]
        linarith [norm_add_le (X z t) (J t x),(hz.2 t ht).2,(lt_min_iff.mp he).2])
    have j : ‖((0:ℝ),J t x)‖ ≤ N*‖x‖ := by simpa using hJ
    have b := hb (P t) ⟨t,ht,rfl⟩ _ (j.trans_lt (lt_min_iff.mp he).1)
    have b' : ‖F t (X z t + J t x) - F t (X z t) -
        fderiv ℝ (Function.uncurry F) (t,X z t) (0,J t x)‖ ≤ η*‖x‖ := by
      simp only [P,Prod.mk_add_mk,add_zero,Function.uncurry_apply_pair] at b
      exact b.trans ((mul_le_mul_of_nonneg_left j (by positivity)).trans_eq
        (by field_simp))
    rw [← sub_sub] at l
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F t (X z t + J t x) - F t (X z t)) _).trans
      (add_le_add (by simpa [sub_sub_sub_cancel_right] using l) b')
  have hh := two_sided hK (mul_nonneg hη.le (norm_nonneg x)) du init bound s hs₀
  apply hh.trans
  have hl : gronwallBound 0 K (η * ‖x‖) T = η * M * ‖x‖ := by
    unfold M
    by_cases h : K = 0
    · simp only [h, gronwallBound_K0]; ring
    · simp only [gronwallBound_of_K_ne_0 h]; ring
  rw [hl]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have eq : η * (M+1) = c := div_mul_cancel₀ c (by positivity)
  linarith

theorem launch_derivative (hT : 0 ≤ T) (hr : 0 < r) (hK : 0 ≤ K)
    (lip : ∀ t ∈ Icc (-T) T, ∀ u ∈ closedBall (0:E) r,
      ∀ v ∈ closedBall (0:E) r, ‖F t u - F t v‖ ≤ K * ‖u-v‖)
    (hs : ∀ᶠ y in 𝓝 z, X y 0 = y ∧ ∀ t ∈ Icc (-T) T,
      HasDerivAt (X y) (F t (X y t)) t ∧ ‖X y t‖ < r/2)
    (smooth : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 (Function.uncurry F) (t,X z t))
    {J : ℝ → E →L[ℝ] E} (h0 : J 0 = ContinuousLinearMap.id ℝ E)
    (dJ : ∀ t ∈ Icc (-T) T, ∀ x, HasDerivAt (fun s => J s x)
      (fderiv ℝ (Function.uncurry F) (t,X z t) (0,J t x)) t)
    (cj : ContinuousOn J (Icc (-T) T)) :
    HasFDerivAt (fun y => X y T) (J T) z :=
  launch_derivative_at hT hr hK lip hs smooth h0 dJ cj T ⟨neg_le_self hT,le_rfl⟩

end PlasmaLean.Circular.FlowVariation
