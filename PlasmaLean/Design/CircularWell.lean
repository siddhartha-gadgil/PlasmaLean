/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularObservable

/-! # Uniform value and angular derivative control for the nonlinear well -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Set Harmonic Axis Filter Topology Metric

variable {p : Poly}

private def mag (p : Poly) (w : ℝ × Plane) := ‖field p w‖
private def rate (p : Poly) (w : ℝ × Plane) :=
  fderiv ℝ (mag p) w ((1:ℝ),speed p w.1 w.2)

private theorem mag_zero (hp : Seed.Fits p) (t : ℝ) :
    mag p (t,0) = 2-cos t := by simp [mag,field,position,axis_strength hp]

private theorem smooth_mag (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 1 (mag p) (t,0) := by
  apply (field_smooth hh t).norm ℝ
  apply norm_ne_zero_iff.mp
  change mag p (t,0) ≠ 0
  rw [mag_zero hp]
  linarith [cos_le_one t]

private theorem rate_zero (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    rate p (t,0) = sin t := by
  have h := ((smooth_mag hh hp t).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s,(0:Plane))) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:Plane)))
  have h' : HasDerivAt (fun s => 2 - cos s) (sin t) t := by
    simpa using (Real.hasDerivAt_cos t).const_sub 2
  unfold rate
  rw [show speed p (t, (0:Plane)).1 (t, (0:Plane)).2 = 0 from velocity_zero hp t]
  exact h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall (fun s => mag_zero hp s)))

private theorem ray_mem (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, g.ray x y e t ∈ closedBall (0:Plane) r := by
  have cr : Continuous (displacement x y) := continuous_iff_continuousAt.mpr
    (fun t => (linearized hh hp x y t).continuousAt)
  filter_upwards [FlowVariation.small_ray (isCompact_Icc (a := -π) (b := π)) cr
    (half_pos hr),g.estimate x y 1 one_pos, closedBall_mem_nhds (0:ℝ) (half_pos hr)]
    with e h1 h2 h3 t ht
  rw [mem_closedBall, dist_zero_right]
  apply (norm_le_norm_sub_add _ (e • displacement x y t)).trans
  have h₁ : ‖e • displacement x y t‖ ≤ r/2 := by simpa using h1 t ht
  have h₃ : ‖e‖ ≤ r/2 := by simpa only [mem_closedBall,dist_zero_right] using h3
  unfold ray
  linarith [h2 t ht]

/-- Every sufficiently small launch along the prescribed direction sees
a strength profile uniformly C¹-close to the on-axis cosine well. -/
theorem near_axis (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |g.strength x y e t - (2-cos t)| < δ ∧
      ∃ d, HasDerivAt (g.strength x y e) d t ∧ |d - sin t| < δ := by
  let W := {w : ℝ × Plane | DifferentiableAt ℝ (mag p) w ∧
    |mag p w - (2-cos w.1)| < δ ∧ |rate p w - sin w.1| < δ}
  have sub : Icc (-π) π ×ˢ ({0} : Set Plane) ⊆ interior W := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change z = 0 at hz
    subst z
    have h := smooth_mag hh hp t
    have hrate : ContinuousAt (rate p) (t,0) :=
      (h.continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const.prodMk_nhds (g.smooth t ht).continuousAt)
    have hm : ContinuousAt (fun w : ℝ × Plane => |mag p w - (2-cos w.1)|) (t,0) :=
      (h.continuousAt.sub (by fun_prop)).abs
    have hd : ContinuousAt (fun w : ℝ × Plane => |rate p w - sin w.1|) (t,0) :=
      (hrate.sub (by fun_prop)).abs
    apply mem_interior_iff_mem_nhds.mpr
    have em := hm.eventually (gt_mem_nhds (show |mag p (t,0) - (2-cos t)| < δ by simp [mag_zero hp,hδ]))
    have ed := hd.eventually (gt_mem_nhds (show |rate p (t,0) - sin t| < δ by simp [rate_zero hh hp,hδ]))
    exact ((h.eventually (by simp)).and (em.and ed)).mono
      (fun _ hw => ⟨hw.1.differentiableAt one_ne_zero, hw.2⟩)
  obtain ⟨U,V,_,ho,hU,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior sub
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hV (mem_singleton _)))
  have lim : Tendsto (fun e : ℝ => e • (x,y)) (𝓝 0) (𝓝 (0 : Plane)) := by
    have c : Continuous (fun e : ℝ => e • (x,y)) := by fun_prop
    simpa only [zero_smul] using c.tendsto 0
  filter_upwards [lim.eventually g.solution, g.ray_mem hh hp x y hr] with e hs he t ht
  have h : (t,g.ray x y e t) ∈ W := interior_subset (hUV ⟨hU ht,hball (he t ht)⟩)
  have hd : HasDerivAt (g.ray x y e) (speed p t (g.ray x y e t)) t := (hs.2 t ht).1
  exact ⟨h.2.1,rate p (t,g.ray x y e t),h.1.hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,g.ray x y e s)) t ((hasDerivAt_id' t).prodMk hd),h.2.2⟩

end PlasmaLean.Circular.Construction.Flow
