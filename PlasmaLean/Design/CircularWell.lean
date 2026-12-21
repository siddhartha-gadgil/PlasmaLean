/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularObservable
public import PlasmaLean.Design.CircularIsolation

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

/-- Uniform over all sufficiently small initial offsets. -/
theorem near_launch (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0:Plane), ∀ t ∈ Icc (-π) π,
      |‖field p (t,g.u z t)‖ - (2-cos t)| < δ ∧
      ∃ d, HasDerivAt (fun s => ‖field p (s,g.u z s)‖) d t ∧ |d - sin t| < δ := by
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
  filter_upwards [g.solution,g.small hh hp r hr] with e hs he t ht
  have mem : g.u e t ∈ closedBall (0:Plane) r := by simpa using (he t ht).le
  have h : (t,g.u e t) ∈ W := interior_subset (hUV ⟨hU ht,hball mem⟩)
  have hd : HasDerivAt (g.u e) (speed p t (g.u e t)) t := (hs.2 t ht).1
  exact ⟨h.2.1,rate p (t,g.u e t),h.1.hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,g.u e s)) t ((hasDerivAt_id' t).prodMk hd),h.2.2⟩

/-- Every sufficiently small launch along the prescribed direction sees
a strength profile uniformly C¹-close to the on-axis cosine well. -/
theorem near_axis (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |g.strength x y e t - (2-cos t)| < δ ∧
      ∃ d, HasDerivAt (g.strength x y e) d t ∧ |d - sin t| < δ := by
  have lim : Tendsto (fun e : ℝ => e • (x,y)) (𝓝 0) (𝓝 (0 : Plane)) := by
    have c : Continuous (fun e : ℝ => e • (x,y)) := by fun_prop
    simpa only [zero_smul] using c.tendsto 0
  exact lim.eventually (g.near_launch hh hp δ hδ)

end PlasmaLean.Circular.Construction.Flow
