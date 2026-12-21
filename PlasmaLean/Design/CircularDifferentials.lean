/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularObservable

/-! # Joint differentials of the magnetic strength and length density -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter Metric
open scoped Topology

variable {p : Poly}

/-- Field strength at a point in angular and transverse coordinates. -/
def magAt (p : Poly) (w : ℝ × Plane) := ‖field p w‖

/-- Length per unit toroidal angle at that same point. -/
def arcAt (p : Poly) (w : ℝ × Plane) := ‖arc p w‖

/-- Both observables are jointly regular near each axis point. Their
transverse derivatives depend only on the radial component. -/
theorem differentials (hh : IsHarmonic p) (hp : Seed.Fits p) (t : ℝ) :
    ContDiffAt ℝ 1 (magAt p) (t,0) ∧ ContDiffAt ℝ 1 (arcAt p) (t,0) ∧
    ∀ v : Plane, fderiv ℝ (magAt p) (t,0) (0,v) = -(2-cos t)*v.1 ∧
      fderiv ℝ (arcAt p) (t,0) (0,v) = v.1 := by
  obtain ⟨r,_,hr,h⟩ := velocity_tube hh hp |t|
  have hv : ContDiffAt ℝ 1 (Function.uncurry (speed p)) (t,0) :=
    ((h t ⟨neg_abs_le t,le_abs_self t⟩).2 0 (mem_closedBall_self hr.le)).2.2
  have hm : ContDiffAt ℝ 1 (magAt p) (t,0) := by
    apply (field_smooth hh t).norm ℝ
    apply norm_ne_zero_iff.mp
    simp [field,position,axis_strength hp]
    linarith [cos_le_one t]
  have ha : ContDiffAt ℝ 1 (arcAt p) (t,0) := by
    have hs : ContDiffAt ℝ 1 (arc p) (t,0) := by
      unfold arc tangent circle
      exact ContDiffAt.add (ContDiffAt.add (by fun_prop) (hv.fst.smul (by fun_prop)))
        (hv.snd.smul contDiffAt_const)
    apply hs.norm ℝ
    have hn : ‖tangent t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
    simp [arc,speed,velocity_zero hp]
    intro hz
    simp [hz] at hn
  refine ⟨hm,ha,?_⟩
  intro v
  have hpath : HasDerivAt (fun e : ℝ => (t,e • v)) (0,v) 0 := by
    simpa using (hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have path {F : ℝ × Plane → ℝ} (hs : ContDiffAt ℝ 1 F (t,0)) :
      HasDerivAt (fun e : ℝ => F (t,e • v)) (fderiv ℝ F (t,0) (0,v)) 0 := by
    have h0 : DifferentiableAt ℝ F (t,(0:ℝ) • v) := by
      rw [zero_smul]; exact hs.differentiableAt one_ne_zero
    have hd := h0.hasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (t,e • v)) 0 hpath
    rw [zero_smul] at hd
    exact hd
  have hvel : DifferentiableAt ℝ (fun e : ℝ => speed p t (e • v)) 0 := by
    have h0 : DifferentiableAt ℝ (Function.uncurry (speed p)) (t,(0:ℝ) • v) := by
      rw [zero_smul]; exact hv.differentiableAt one_ne_zero
    exact h0.comp (f := fun e : ℝ => (t,e • v)) 0 hpath.differentiableAt
  have hstep : HasDerivAt (fun e : ℝ => e • v) v 0 := hpath.snd
  have hvar := cylindrical_variations hh hp t (R := fun e : ℝ => 1+(e • v).1)
    (Z := fun e => (e • v).2) (U := fun e => (speed p t (e • v)).1)
    (V := fun e => (speed p t (e • v)).2)
    (by simp) (by simp) (by simp [speed,velocity_zero hp]) (by simp [speed,velocity_zero hp])
    (hstep.fst.const_add 1) hstep.snd hvel.fst.hasDerivAt hvel.snd.hasDerivAt
  exact ⟨(path hm).unique hvar.1,(path ha).unique hvar.2⟩

/-- Small launches stay uniformly near the axis over the complete mirror bracket. -/
theorem ray_small {T : ℝ} (g : Flow p T) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (x y δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-T) T, ‖g.ray x y e t‖ < δ := by
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  have cr : Continuous (displacement x y) := continuous_iff_continuousAt.mpr
    (fun t => (linearized hh hp x y t).continuousAt)
  filter_upwards [FlowVariation.small_ray (isCompact_Icc (a := -T) (b := T)) cr
    (half_pos hδ),g.estimate x y 1 one_pos, ball_mem_nhds (0:ℝ) (half_pos hδ)]
    with e h1 h2 h3 t ht
  have h₁ : ‖e • displacement x y t‖ ≤ δ/2 := by simpa using h1 t ht
  have h₃ : ‖e‖ < δ/2 := by simpa only [mem_ball,dist_zero_right] using h3
  unfold ray
  linarith [h2 t ht, norm_le_norm_sub_add (g.u (e • (x,y)) t) (e • displacement x y t)]

end PlasmaLean.Circular.Construction.Flow
